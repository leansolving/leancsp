import Lean
import CSP.L2S.Backends.PB.Core
import CSP.L2S.Backends.PB.Serialize

namespace CSP.L2S.PB

/-!
# PB backend — the `csp_reflect_unsat` and `csp_decide` commands

Two ways to register `name : PBCatcher.Reflect.formulaUnsat cs` from a PB UNSAT
certificate, both discharging the kernel proof through pb-catcher's reflection
checker via `PBCatcher.Reflect.mkFormulaUnsatProof` (one per-use native axiom):

* **`csp_reflect_unsat name cs numVars "proof.pbp"`** reads a *committed* kernel
  proof file, so no external solver runs at build time.
* **`csp_decide name cs numVars`** serializes `cs` to OPB at elaboration time and
  shells out to RoundingSat and veripb to produce the proof.  **Not hermetic** —
  use it interactively to generate a certificate, then commit the `.pbp`.

For committed theorems prefer `csp_unsat_file` (`GenericEncode.lean`), which
derives `cs` from the CSP itself.  RoundingSat, veripb, the serializer and the
`.opb`/`.pbp` files stay outside the trust base: the checker rejects a wrong
certificate, so elaboration fails rather than producing a bad theorem. -/

open Lean Lean.Elab Lean.Elab.Command Lean.Meta

/-- Register `declName : PBCatcher.Reflect.formulaUnsat csExpr` from a kernel proof
    string, discharged by `PBCatcher.Reflect.mkFormulaUnsatProof` (one native
    evaluation of the fast checker, recorded as a per-use axiom
    `_native.<tacName>.ax_*`).  The certificate is untrusted: if the checker
    rejects it, elaboration fails with an error. -/
private def registerFormulaUnsat (tacName declName : Name) (csExpr numVarsExpr : Expr)
    (proofStr : String) : TermElabM Unit := do
  let unsatProof ← PBCatcher.Reflect.mkFormulaUnsatProof tacName csExpr numVarsExpr
    proofStr (some (← getRef))
  let finalType := mkApp (mkConst ``PBCatcher.Reflect.formulaUnsat) csExpr
  addDecl <| Declaration.thmDecl {
    name := declName, levelParams := [], type := finalType, value := unsatProof }

/-- Elaborate the shared `cs`/`numVars` arguments to `(Array Sat.PB.Constr, Nat)`
    expressions, instantiating metavariables. -/
private def elabUnsatArgs (cs numVars : Syntax) : TermElabM (Expr × Expr) := do
  let csExpr ← Term.elabTerm cs
    (some (mkApp (mkConst ``Array [.zero]) (mkConst ``Sat.PB.Constr)))
  let csExpr ← instantiateMVars csExpr
  let numVarsExpr ← Term.elabTerm numVars (some (mkConst ``Nat))
  let numVarsExpr ← instantiateMVars numVarsExpr
  return (csExpr, numVarsExpr)

/-- `csp_reflect_unsat name cs numVars "proof.pbp"` registers
    `name : PBCatcher.Reflect.formulaUnsat cs` from a committed VeriPB kernel proof,
    checked by pb-catcher's reflection checker (`mkFormulaUnsatProof`). -/
elab "csp_reflect_unsat " name:ident ppSpace cs:term:max ppSpace
    numVars:term:max ppSpace proofFile:str : command => do
  let declName := (← getCurrNamespace) ++ name.getId
  let proofPath := proofFile.getString
  liftTermElabM do
    let (csExpr, numVarsExpr) ← elabUnsatArgs cs numVars
    let proofStr ← IO.FS.readFile proofPath
    registerFormulaUnsat `csp_reflect_unsat declName csExpr numVarsExpr proofStr
    logInfo m!"Registered {declName} : formulaUnsat (pb-catcher reflection)"

/-- Run an external command, throwing on non-zero exit; returns stdout. -/
private def runCmd (cmd : String) (args : Array String) (ctx : String) :
    IO String := do
  let r ← IO.Process.output { cmd := cmd, args := args }
  if r.exitCode != 0 then
    throw <| IO.userError
      s!"{ctx}: `{cmd}` failed (exit {r.exitCode})\nstderr:\n{r.stderr}\nstdout:\n{r.stdout}"
  return r.stdout

/-- Substring test (`pat` occurs in `s`). -/
private def strContains (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- Serialize `cs` to OPB by compiling and running the untrusted serializer
    (`Serialize.toOPBString`) on the elaborated constraint array. -/
private unsafe def evalOPBUnsafe (csExpr numVarsExpr : Expr) : TermElabM String :=
  evalExpr String (mkConst ``String) (mkApp2 (mkConst ``toOPBString) csExpr numVarsExpr)

@[implemented_by evalOPBUnsafe]
private opaque evalOPB (csExpr numVarsExpr : Expr) : TermElabM String

/-- `csp_decide name cs numVars` serializes `cs` to OPB, runs RoundingSat + veripb
    at elaboration time, and registers `name : PBCatcher.Reflect.formulaUnsat cs`.
    **Not hermetic** — needs `roundingsat` and `veripb` on `PATH`. -/
elab "csp_decide " name:ident ppSpace cs:term:max ppSpace
    numVars:term:max : command => do
  let declName := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let (csExpr, numVarsExpr) ← elabUnsatArgs cs numVars
    -- Serialize cs to OPB by evaluating the untrusted serializer at elaboration.
    let opb ← evalOPB csExpr numVarsExpr
    -- Scratch dir for the .opb / .pbp pipeline.
    let tmp := (← IO.Process.output { cmd := "mktemp", args := #["-d"] }).stdout.trimAscii.toString
    if tmp.isEmpty then throwError "csp_decide: mktemp returned an empty path"
    let opbPath := System.FilePath.mk s!"{tmp}/instance.opb"
    let augPath := s!"{tmp}/proof.pbp"
    let kernelPath := s!"{tmp}/kernel.pbp"
    let rm : IO Unit := do
      let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmp] }
    try
      IO.FS.writeFile opbPath opb
      let rsOut ← runCmd "roundingsat" #[opbPath.toString, s!"--proof-log={augPath}"]
        "RoundingSat"
      unless strContains rsOut "s UNSATISFIABLE" do
        throwError
          "csp_decide: RoundingSat did not report UNSATISFIABLE — the CSP may be \
           satisfiable, or the OPB was rejected.\nRoundingSat output:\n{rsOut}"
      let _ ← runCmd "veripb" #["--elaborate", kernelPath, opbPath.toString, augPath] "veripb"
      let proofStr ← IO.FS.readFile (System.FilePath.mk kernelPath)
      registerFormulaUnsat `csp_decide declName csExpr numVarsExpr proofStr
      rm
      logInfo m!"Registered {declName} : formulaUnsat (RoundingSat + veripb, pb-catcher reflection)"
    catch e =>
      rm
      throw e

end CSP.L2S.PB
