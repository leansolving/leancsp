# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- `product_rel_var` with a scope of two variables and `=`, `≤`, `<`, `≥`, `>` is now encoded
  in the PB backend, with no auxiliary variables. Longer scopes still emit nothing.
- `≠` for `product_rel_var` with a scope of two variables, as one clause per value pair.
- Four UNSAT theorems over `product_rel_var` with committed certificates
  (`Problems/Product.lean`).

## [0.3.0] - 2026-12-09

This release moves LeanCSP to Lean 4.36 and replaces PBLean with its successor, pb-catcher.
Certificates are checked faster, and the experiment results are regenerated under the new
toolchain.

### Changed

- Lean 4.36.0 and Mathlib v4.36.0 (from 4.30.0 and v4.30.0).
- [pb-catcher](https://github.com/leansolving/pb-catcher) v0.8.0 replaces PBLean v0.3.1
  as the Lean dependency that provides the verified checker.
- Certificate theorems are built with `PBCatcher.Reflect.mkFormulaUnsatProof` instead of a
  `Lean.ofReduceBool` term, which Lean 4.36 no longer provides. Each theorem now depends on one
  native axiom of its own, e.g. `php_5_4_unsat._native.csp_unsat_file.ax_1_1`, in place of
  `Lean.ofReduceBool` and `Lean.trustCompiler`. The axiom states that pb-catcher's fast checker
  accepts the certificate. Upstream proves the fast checker equal to the verified checker
  (`checkProofBoolFast_eq`), and this equality is part of each proof term.
- Checking certificates is faster. On the machine of the v0.2.0 run, the native checker is
  about 5–8× faster on the largest instance of each experiment family, and the Lean check of
  the S(4) = 44 upper bound takes 25.5 s instead of 74.3 s.
- The experiment results in `experiments/*/results/` are regenerated under Lean 4.36 and
  pb-catcher 0.8.0. The solver runs and proofs are identical to v0.2.0; only the checking times
  changed. `experiments/README.md` lists the tool versions and hardware of both runs.

### Fixed

- Enabling the S(4) = 44 theorems in `CSP/L2S/EndToEnd/SchurCertify.lean`, as
  `experiments/README.md` describes, failed with a heartbeat timeout. The disabled block now
  sets `maxHeartbeats 0` and builds in about 30 s once enabled.

### Added

- A Citing section in `README.md`.

## [0.2.0] - 2026-07-28

This release adds the unsatisfiability side of the project. LeanCSP could already model a
CSP and export it to a solver; it can now also prove a CSP unsatisfiable, with the result
checked by the Lean kernel rather than taken on the solver's word.

### Added

- Verified pseudo-Boolean backend (`CSP/L2S/Backends/PB/`, 22 modules). A finite-domain
  CSP is compiled to PB constraints through a Lean-verified order encoding, an external PB
  solver proves the result unsatisfiable, and the solver's proof is re-checked in the
  kernel to yield `¬ csp.isSatisfiableInt`. The solver and the proof elaborator are
  untrusted; a faulty proof makes the theorem fail to elaborate rather than go through.
- One general soundness theorem, `csp_sat_pb_sat`: every satisfiable `IntCSP` has a
  satisfiable PB encoding. `csp_unsat` is its contrapositive. Instances carry no soundness
  hypotheses of their own, so a new problem is one line plus a certificate file.
- `csp_unsat_file`, which loads a committed VeriPB certificate at compile time and
  discharges the reflection check with a `Lean.ofReduceBool` term. The axiom stays stable
  and nameable across theorems instead of becoming a fresh per-theorem `native_decide`
  axiom.
- Encoder coverage for all 51 `IntConstraint` constructors, with per-pattern soundness.
  Four carry no PB constraints, soundly: `bound` builds the domains, `disjunctive` and
  `unknown` have semantics `True`, and `product_rel_var` is non-linear and is dropped.
- 50 end-to-end UNSAT theorems over 50 committed certificates, covering pigeonhole, graph
  colouring, odd cycles, Schur, van der Waerden, Ramsey, Paley, Langford, Sudoku, Latin
  squares, magic hexagon, mutilated chessboards, N-Queens, peaceable armies, and four
  circuit verification problems.
- `csp_sat_file` (`CSP/L2S/Witness.lean`), the satisfiability counterpart. An external
  solver's witness is re-checked by kernel `decide`, so lower-bound theorems depend on no
  reflection axioms at all.
- `CSP/L2S/EndToEnd/`, which states results about the original CSP by transporting a
  certificate about a symmetry-broken variant back through a verified symmetry break.
  This includes the exact Schur numbers S(2) = 4 and S(3) = 13, each bracketed by a
  witness below and a certificate above, and the kernel-checked S(4) >= 44.
- Value precedence (Law-Lee) as a verified domain symmetry-breaking constraint, with the
  hypotheses discharged for graph colouring, Schur, Ramsey, van der Waerden and pigeonhole.
- Further symmetry-breaking and equivalence proofs: Schur, Sudoku, Latin square, matching,
  mutilated chessboard and Langford. `CSP/L2S/Proofs/` grows from 11 to 25 modules.
- `SchurReversalCounterexample.lean`, a cautionary example. The strict lexicographic
  reversal leader is a sound symmetry break for van der Waerden but not for ordinary
  Schur, and the backend certifies the false UNSAT claim that results.
- `experiments/`, a reproducible harness for three studies: proof length under cutting
  planes against resolution, the effect of symmetry breaking on solving and checking cost,
  and the exact Schur numbers. See `experiments/README.md`.
- Four more example problems, bringing `CSP/L2S/Tests/lean/` to 36.
- `equivalent_iff_pi_equivalent`: equivalence is exactly the existence of a π-equivalence,
  assuming the assignment type is nonempty. Only the `if` direction was available before.

### Changed

- A CSP is a list of constraints, `abbrev CSP VarIndex DomainType := List
  (DynamicConstraint VarIndex DomainType)`, replacing the structure that paired a `domain`
  field with a constraint list. A domain restriction is itself a unary constraint, so the
  field duplicated what the list already expresses. `is_solution` loses its
  `valid_assignment` conjunct, and `empty_csp`, `add_constraint` and `add_constraints`
  become `[]`, `cons` and `append`. This is a breaking change for existing models.
- Symmetries are defined at the level of solutions: `DomainSymmetry` and `VariableSymmetry`
  say that a transformation maps solutions to solutions, and per-constraint invariance
  becomes a sufficient condition for them rather than part of the definition.
  `DomainSymmetryFamily` is now `DomainEquivFamily`, a dependent function assigning each
  variable a permutation of its domain type, and the two symmetry-breaking predicates are
  `domainSymmetryBreakingConstraint` and `variableSymmetryBreakingConstraint`.
- `toHeterogeneous` is folded into `embed`, now the list map `csp.constraints.map
  toDynamic`, so the embedding is a list map rather than a record with a `Set.univ` field.
- `HomogeneousCSP` is now `IntCSP`, and constraint satisfaction is pattern-determined:
  `satisfiesConstraintInt c a := patternHolds c a`. A constraint's meaning is a function of
  its finite pattern rather than an opaque checker, which is what makes a single generic
  encoder possible. This is a breaking change for existing models.
- Lean 4.24.0-rc1 to 4.30.0, with Mathlib pinned to the matching release.
- Documentation consolidated into `README.md` and `experiments/README.md`.

### Removed

- The `Canonical` dependency, which was imported but never used.
- `CircuitTwinSymmetryBreaking.lean` and `ParityPathCSP.lean`.
- `CSP/Transport.lean`. Its cast-transport lemmas served only the domain-membership step of
  the old variable-symmetry proof.
- `valid_assignment`, `satisfies_all_constraints`, the domain-compatibility predicates
  `domain_symmetry` and `variable_symmetry`, `general_symmetry_breaking_constraint`, and the
  group structure on domain symmetry families, all made vacuous or unused by the above.
- The older benchmarking harness under `CSP/L2S/Proofs/Experiments/`, replaced by
  `experiments/`.

## [0.1.0] - 2025-12-02

Initial release of LeanCSP.

### Added

- Core CSP formalization with equivalence, equisatisfiability, and symmetry-breaking proofs
- L2S (LeanToSolver) framework with 50+ constraint types
- MiniZinc and SMT-LIB backend code generation
- Verified symmetry breaking for N-Queens, Graph Coloring, and Latin Square
- Verified equivalence proofs for N-Queens and Graph Coloring formulations
- Circuit optimization theorems (Unreachable Input Elimination, Parity Path)
- 32 example problems
