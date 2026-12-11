# Experiments

Three studies, run from one entry point. The `results/` directories are committed; the
`artifacts/` directories are regenerated on each run and gitignored.

| Study | Measures |
|---|---|
| **scaling** | Proof length in proof steps, VeriPB (cutting planes) against DRAT (resolution) |
| **sbc** | Solving cost with and without a symmetry-breaking constraint, and the cost of checking the resulting certificate |
| **schur** | The exact Schur numbers S(2), S(3), S(4) |

## 1. Setup

Build the project first, which also pins the precompiled pb-catcher checker that the SBC study's
in-Lean timings assume:

```bash
lake build
```

Then put the solvers on `PATH`. RoundingSat may instead be given as `$ROUNDINGSAT`.

| Tool | Used by | Required? |
|---|---|---|
| `roundingsat` | all three studies | yes |
| `veripb` | all three studies | yes |
| `cadical`, `drat-trim` | scaling, DRAT side | optional, else the row is `TOOL-MISSING` |
| `minizinc` | schur, SAT witnesses | optional |

Python 3.9+ as `python3`. `matplotlib` is needed only for the scaling figures; without it the
CSVs and pgfplots `.dat` files are still written and only the figure rendering is skipped.

### Versions used for the committed results

The committed results come from the v0.3.0 run. The v0.2.0 column records the run of the
previous release; the two share the machine and every external tool, so they differ only in
the Lean side.

| | v0.3.0 run (2026-12-07) | v0.2.0 run |
|---|---|---|
| Lean / Mathlib | 4.36.0 / v4.36.0 | 4.30.0 / v4.30.0 |
| Verified checker | pb-catcher 0.8.0 | PBLean 0.3.1 |
| RoundingSat | commit `d4edbf7` | commit `d4edbf7` |
| VeriPB | 3.0.2 | 3.0.2 |
| CaDiCaL | 1.7.3 | 1.7.3 |
| MiniZinc | 2.11.0: Gecode 6.6.0 for S(2)/S(3), Chuffed 0.14.0 for S(4) | Gecode for S(2)/S(3), Chuffed for S(4) |

Hardware for both: AMD Ryzen 5 PRO 8540U, 32 GB RAM, local SSD; timeout 600 s per
solver/checker invocation (`lib/harness.py`, `lib/scaling_sweep.py`).

Between the two runs the deterministic data is identical: RoundingSat conflicts and
deterministic time, VeriPB proof lengths, certificate sizes and every status, for all 172 SBC
and 43 scaling instances. The v0.3.0 run was also repeated on a second machine (AMD Ryzen 9
5900X) with the same outcome for all of that data.

Keep the checkout on a local disk when timing. The in-Lean timings subtract an imports-only
`lake env lean` baseline, about 2.3 s on the machine above. On a network-mounted home
directory the baseline rose to about 9 s and varied by several seconds, which swamped the
smaller measurements.

Note: PB solving times vary strongly across RoundingSat builds and machines; in particular the
S(4) upper-bound instance (n = 45, solved in ~43 s on the machine above) can exceed the default
600 s timeout elsewhere — raise `TIMEOUT` in `lib/harness.py` if the schur run reports TIMEOUT.

```bash
python3 -m venv .venv && source .venv/bin/activate && pip install matplotlib
```

## 2. Run

```bash
export ROUNDINGSAT=/path/to/roundingsat        # if not on PATH

python3 experiments/run.py preflight            # check tools only
python3 experiments/run.py scaling
python3 experiments/run.py sbc
python3 experiments/run.py schur
python3 experiments/run.py all
```

Each subcommand preflights first, checking the tools and building `checkbench` and pb-catcher.
Add `--smoke` for a quick pass over the two smallest instances per family, written to
gitignored `*.smoke.*` files. Schur has no smoke mode: `all --smoke` runs it in full and
overwrites the committed `schur_exact/results/timings.csv`, so restore that file with
`git checkout` afterwards. Restrict to families with e.g.
`python3 experiments/run.py sbc php oddcycle`.

The full SBC run takes a few hours. Some instances without a symmetry-breaking constraint
time out by design; those families are flagged `censored=1` in `sbc_table.csv` and their
speedups are lower bounds. Certificates can reach hundreds of megabytes.

## 3. Output

| Study | Files |
|---|---|
| scaling | `scaling/results/scaling.csv`, per-family CSVs, `.dat` and `.png` |
| sbc | `sbc/results/sbc_scaling.csv` per instance, aggregated into `sbc_table.csv` |
| schur | `schur_exact/results/timings.csv` |

Render the SBC table as LaTeX with `python3 experiments/lib/latex_table.py`.

The SBC study records two separate checking costs per instance: `check_ns`, the compiled
`checkProofBoolFast` measured by the `checkbench` executable, and `pipeline_net_s`, a real
`lake build` of one reflection theorem net of an imports-only baseline. A `check_status` of
`FALSE` means the certificate was rejected, so that timing is never a checking cost.

Net timings are clamped at 0. For the smallest instances the true value is below the
run-to-run noise of the baseline, about 0.3 s, so a `pipeline_net_s` of 0 means "below the
noise", not "free". In the v0.3.0 run this applies to 7 of the 169 checked instances.

## 4. Enabling the S(4) upper bound

S(2) and S(3) build from committed certificates. The S(4) certificate (~102 MB) is too large to
commit, so its theorems ship disabled. To enable them, either download
`schur_4_45_vp_kernel.pbp` from Zenodo (<https://doi.org/10.5281/zenodo.25092698>) and place it at
`experiments/schur_exact/artifacts/schur_4_45_vp_kernel.pbp`, or regenerate it:

```bash
python3 experiments/run.py schur     # writes artifacts/schur_4_45_vp_kernel.pbp
```

Then remove the `/-` and `-/` around the S(4) block at the end of
`CSP/L2S/EndToEnd/SchurCertify.lean` and rebuild:

```bash
lake build CSP.L2S.EndToEnd.SchurCertify
```

## 5. Regenerating a certificate

```bash
python3 experiments/gen_cert.py <Module> <cspExpr> <out>
```

This writes `CSP/L2S/Backends/PB/Problems/certs/<out>.pbp`, overwriting any existing file of
that name, and prints the `numVars` argument to pass to `csp_unsat_file`.

## 6. Note on the Lean-side writes

The SBC study writes throwaway modules under `CSP/L2S/Backends/PB/Bench/` and deletes them
afterwards, because `lake build` only kernel-checks modules under `CSP/`. An interrupted run
can leave a `ChkTmp.lean` and a large `certs/ChkTmp.pbp` behind. Delete them, or a later bare
`lake build` will try to kernel-check that stale certificate.

All other scratch files go to `experiments/.tmp/`, which is gitignored and safe to delete.
Nothing is written outside the checkout.
