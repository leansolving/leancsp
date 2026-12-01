import Lake
open Lake DSL

package "CSP" where
  version := v!"0.2.0"

require "mathlib" from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

-- pb-catcher: the verified VeriPB proof checker (`checkProofBool` / `checkProof_sound`,
-- `Reflect.mkFormulaUnsatProof`). Its precompiled `PBCatcherReflect` library runs the
-- fast checker natively when a certificate theorem is elaborated.
require PBCatcher from git
  "https://github.com/leansolving/pb-catcher" @ "v0.8.0"

@[default_target]
lean_lib "CSP" where
  -- Build the root *and all submodules*, so a bare `lake build` re-checks every
  -- committed certificate; the default single-root glob would compile only `CSP.lean`.
  globs := #[.andSubmodules `CSP]

-- Times the compiled `checkProofBoolFast` on a certificate; used by the experiments.
lean_exe checkbench where
  srcDir := "experiments/lib"
  root := `CheckBench
