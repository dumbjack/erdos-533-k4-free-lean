# Erdős Problem 533 — Ramsey–Turán Bounds for Triangle-Free Subsets in $K_r$-Free Graphs (Lean 4)

## 1. Mathematical Statement

This repository provides a unified Lean 4 / Mathlib formalization of three known theorems of Erdős, Hajnal, Simonovits, Sós, and Szemerédi (1994) on the Ramsey–Turán density $\delta_3(r)$ from `FormalConjectures/ErdosProblems/533.lean` (all holding for all sufficiently large $n$, `∀ᶠ n in atTop`):

1. `Erdos533.erdos_533.variants.ehsss_upper`: $\delta_3(5) \le 1/12$.
2. `Erdos533.erdos_533.variants.delta_seven_ge_quarter`: $\delta_3(7) \ge 1/4$ (via Erdős–Rogers 1962).
3. `Erdos533.erdos_533.variants.delta_four_eq_zero`: $\delta_3(4) = 0$.

## 2. Background and Significance

All three theorems characterize the same Ramsey–Turán threshold $\delta_3(r)$ (maximum edge density of $K_r$-free graphs with no linear-size triangle-free induced subgraph) from EHSSS (1994) and the same upstream file `FormalConjectures/ErdosProblems/533.lean`.

## 3. Scope and Limitations

This repository formalizes the three known variant theorems listed above (all `EXACT` matches to upstream). It does not resolve the open main conjecture of Erdős Problem 533 (`K_5`-free graphs with $\delta n^2$ edges).

## 4. Proof Overview

- `Solution/EhsssUpper.lean`: Proves $\delta_3(5) \le 1/12$ via neighborhood degree/density analysis.
- `Solution/DeltaSeven.lean`: Proves $\delta_3(7) \ge 1/4$ via the Erdős–Rogers construction.
- `Solution/DeltaFour.lean`: Proves $\delta_3(4) = 0$ by extracting a linear-size triangle-free neighborhood from dense $K_4$-free graphs.

## 5. Formalization Contributions

- Formalization of three known Ramsey–Turán theorems for Erdős Problem 533 in Lean 4.36.0 / Mathlib with zero `sorry` in `Solution` (`Challenge.lean` intentionally retains `sorry` placeholders for comparator verification) and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Relationship to Prior Work

Consolidates three prior standalone repositories prior to Palomar registration:
- `dumbjack/erdos-533-ehsss-upper-lean` (`ea75665da8ab77ef8fdab95a1ea1f148d5c32f0f`)
- `dumbjack/erdos-533-delta-seven-lean` (`43cd4839c29901e0f9219e5b4726e50afa1ae310`)
- `dumbjack/erdos-533-delta-four-lean` (`53d644664a2882b31faeea4595dbd4819424930e`)

## 7. Upstream Alignment

All three statements are verified `EXACT` against `FormalConjectures/ErdosProblems/533.lean` at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`.

## 8. Verification

Verified locally with `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution`; `Challenge.lean` intentionally retains `sorry` placeholders for comparator verification), `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `pp.all` 0-diff, and official Palomar Preflight.

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- P. Erdős, A. Hajnal, M. Simonovits, V. T. Sós, and E. Szemerédi, *On the Ramsey-Turán numbers of graphs*, Combinatorica 14 (1994), 139–162.
- License: Apache-2.0.
