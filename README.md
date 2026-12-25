# Exact Chordal-Sparse Lasserre Level-2 Moment-SOS & Lean 4.36.0 Certified ε-Optimality Brackets for Looped Hydraulic and 4th-Generation District Heating Networks

Author: **Anders Houlberg**, Ainders Math Lab, Copenhagen ([ORCID: 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))
License: **Apache-2.0**
Toolchain: **Lean `v4.36.0` / Mathlib `v4.36.0`**

## Overview

This repository provides a self-contained, zero-`sorry`, zero-floating-point-trust Lean `v4.36.0` formalization certifying tight global **$\varepsilon$-optimality brackets** via exact rational **Chordal-Sparse Lasserre Level-2 Putinar Sum-of-Squares (SOS)** decompositions alongside **machine-checked relaxation embeddings and strict Level-1 relaxation failure proofs** on two synthetic, canonically parameterized looped energy-fluid network benchmarks inspired by published Aalborg University/Grundfos hydraulic and DTU/Danfoss 4th-generation district heating (4GDH) governing equations (implying no corporate endorsement or proprietary dataset use):

1. **`DK11SOS.hydraulic_2loop_certified_global_opt`** (**Benchmark A — Synthetic 2-Loop Meshed Hydraulic Pump Network**):
   - 5-node, 5-pipe, 2-loop meshed network governed by raw nonsmooth Darcy–Weisbach head loss $h_i - h_j = r_e q_e |q_e|$ across **all real flow directions** ($q_e \in \mathbb{R}$), main & booster variable-speed centrifugal pumps ($\Delta h = a_0 \omega^2 + a_1 \omega q - a_2 q^2$), a dimensionless quadratic pumping-power surrogate, and competing service-pressure bounds ($h_3 \le 5$, $h_4 \ge 7.5$).
   - Proves that every physically feasible state satisfies the global lower bound $7577/1000 = 7.577$ and unique flow-sign regime $q_1 \ge 0, q_2 \ge 0, q_3 < 0, q_4 \ge 0, q_5 < 0$ (algebraically eliminating all 31 alternative flow-direction sign patterns), and proves existence of a physically feasible state with power $\le 7579/1000$ ($0.026\%$ certified $\varepsilon$-optimality bracket). In `DK11SOS/BenchmarkA.lean`, the lower bound is proved using two $10 \times 10$ chordal clique Gram blocks plus Putinar inequality/equality multipliers, and the upper bound is proved via an explicit closed-form `Real.sqrt` feasible witness.

2. **`DK11SOS.dh4g_looped_certified_global_opt`** (**Benchmark B — Synthetic Looped Coupled Thermo-Hydraulic 4G District Heating Network**):
   - 4GDH supply-return loop ($c_p = 4.18\,\mathrm{kJ}/(\mathrm{kg}\cdot\mathrm{K})$, $P_{\text{load}} = 313.5\,\mathrm{kW}$, $55\text{--}75\,^\circ\mathrm{C}$ CHP supply, $48\,^\circ\mathrm{C}$ waste-heat prosumer injection, $30\,^\circ\mathrm{C}$ return, Darcy–Weisbach hydraulics in $10\,\mathrm{m} \approx 1\,\mathrm{bar}$ head units, variable-speed circulation pump, fixed per-pipe temperature drops, bilinear thermal junction mixing at Nodes 2 and 3; return-pipe hydraulics omitted).
   - Proves that every physically feasible state satisfies the global lower bound $511/25 = 20.44$ and proves existence of a physically feasible state with cost $\le 4089/200 = 20.445$ ($0.024\%$ certified $\varepsilon$-optimality bracket). In `DK11SOS/BenchmarkB.lean`, the lower bound is proved using two $15 \times 15$ chordal clique Gram blocks (hydraulic clique + thermal clique) plus Putinar multipliers, and the upper bound is proved via an explicit closed-form `Real.sqrt` feasible witness.

3. **`DK11SOS.level1_relaxation_strict_failure`** (**Machine-Checked Relaxation Embeddings & Strict Failure**):
   - Formally proves that every physically feasible Benchmark A state satisfies `IsFeasibleHydraulic2LoopOneSidedFriction` and admits an objective-preserving $5 \times 5$ moment matrix in `IsFeasibleHydraulic2LoopShor`, and that every physically feasible Benchmark B state admits an objective-preserving $6 \times 6$ moment matrix in `IsFeasibleDH4GLoopedShor` (proved via rank-1 outer products in `DK11SOS/ShorFailure.lean`).
   - Proves existence of relaxation-feasible points and PSD moment matrices with strict gaps below the certified lower bounds: one-sided Darcy–Weisbach friction relaxation on Benchmark A at $\le 237/50 = 4.74 < 7.577$ ($\ge 37.4\%$ gap); box-strengthened Level-1 Shor SDP (single-variable degree-2 box products, without cross-variable McCormick/RLT cuts) on Benchmark A at $\le 101/20 = 5.05 < 7.577$ ($\ge 33.35\%$ gap) and on Benchmark B at $\le 393/20 = 19.65 < 20.44$ ($\ge 3.86\%$ gap), proved in `DK11SOS/ShorFailure.lean` via an explicit rational state and `CholeskyNat`-certified $5 \times 5$ and $6 \times 6$ rational PSD moment matrices.

## Pure Exact-`Nat` Certificate Checking Architecture

- **PSD Verification (`DK11SOS/CholeskyNat.lean`):** All six rational PSD matrices (two $10 \times 10$ Benchmark A Gram blocks, two $15 \times 15$ Benchmark B Gram blocks, and the $5 \times 5$ and $6 \times 6$ Shor counterexample moment matrices) are certified positive semidefinite in pure exact natural-number arithmetic (`SNat`) via a scaled Cholesky approximation ($S = 2^{30}$, $S^2 = 2^{60}$, $\mathrm{DEN} = 1$) combined with an exact integer symmetric diagonal-dominance check on the residual $E = 2^{60} W - R R^\top$.
- **Polynomial Identity Verification (`DK11SOS/Poly5.lean`):** The Putinar SOS identities combining the clique Gram blocks, explicit scaled rational SOS inequality multipliers (`sosScaled5`), and polynomial equality multipliers are verified via canonical normalized pure-`Nat` polynomial equality (`polyEq5`) by Lean kernel `rfl`, with zero `native_decide` and zero floating-point arithmetic.
- **Challenge / Solution Interface (`comparator.json`):** `Challenge.lean` imports only allowlisted Mathlib modules and states the three flagship theorems with deliberate `sorry` placeholders; `Solution.lean` proves them without importing `Challenge.lean`, using only standard axioms `[propext, Classical.choice, Quot.sound]`. `Comparator` mechanically verifies agreement of the three selected theorem types and permitted axioms between isolated `Challenge.lean` and `Solution.lean` builds (rather than checking textual file identity).

## Building and Verification

Requires Lean `v4.36.0` (matching `lean-toolchain`) and Lake:

```bash
# Clean build with warnings treated as errors
lake --wfail build Solution DK11SOS

# Fresh kernel replay of Solution and all dependencies
lake env leanchecker --fresh -v Solution
```

To run the optional companion 6-gate multi-kernel script from the companion release archive (requires separately installed `leanexport`, `nanoda_bin`, and `con-ron` binaries and a fresh output directory name):

```bash
bash ../scripts/verify_4kernels.sh ../verify_local
```

The companion `v1.0.0` release archive (distributed via GitHub Releases and Zenodo alongside this repository) contains the technical paper (`dk11_grundfos_danfoss_sos.pdf`), exact-rational Clarabel SDP synthesis and multi-loop scaling scripts (`synthesize_dk11_certs.py`, `gen_dk11_lean_certs.py`, `export_numerical_benchmarks.py`), numerical data (`certs_dk11.json`, `numerical_benchmarks.json`), rounding diagnostics (`docs/cert_synthesis.log`), prior-art audit (`docs/PRIOR_ART_AUDIT.md`), and full multi-kernel verification receipts (`verify_run4/`).

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
