# Counterexample to Problem 3.26 / Kokorin Problem 28 (`FORM-21557`)

[![Verify Lean 4](https://github.com/sntntHb/kokorin-problem-326-centralizer-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/kokorin-problem-326-centralizer-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24832136.svg)](https://doi.org/10.5281/zenodo.24832136)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4256](https://img.shields.io/badge/unsolved--science-PR%20%234256-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4256)

This repository resolves in the negative **Problem 3.26** (A. I. Kokorin, *Linearly Ordered Groups* `[KK72]`, Problem 28) from V. V. Bludov, A. M. W. Glass, V. M. Kopytov, and N. Ya. Medvedev, *Unsolved Problems in Ordered and Orderable Groups* ([arXiv:0906.2621](https://arxiv.org/abs/0906.2621), `source/main.tex` lines 974–975):

> **Problem 3.26:** If the centraliser of a relatively convex subgroup is $R^{\ast}$-isolated, then is the centraliser relatively convex?

Previously, Kokorin and Kopytov (1968, *Kourovka Notebook* 3.18) resolved the weaker version without $R^{\ast}$-isolation in the negative. We refute the strengthened $R^{\ast}$-isolated statement (Answer: **No**).

---

## Zenodo Archive

- **Version `v1.0.0` DOI:** [`10.5281/zenodo.24832136`](https://doi.org/10.5281/zenodo.24832136) ([Record 24832136](https://zenodo.org/records/24832136))
- **Concept DOI (all versions):** [`10.5281/zenodo.24832135`](https://doi.org/10.5281/zenodo.24832135)

## Counterexample Functor `(Q, F, \pi) -> (G, C)`

Let $Q$ be any left-orderable $R^{\ast}$-group that is **not** bi-orderable (such groups exist by Comment 2.1 of `arXiv:0906.2621`, citing `[B295]`, `[R296]`, `[BL]`, and explicitly via Akhmedov–Thorne [arXiv:2303.07499] $2$-generator one-relator groups $\Gamma_q$, $q \ge 8$, with Alexander polynomial $2t^2 - t + 2$, discriminant $-15 < 0$). Fix a strict total left-invariant order $\prec$ on $Q$, and let $\pi : F \twoheadrightarrow Q$ be a surjective homomorphism from a bi-orderable group $(F, <_F)$ (e.g., $F = F_2$).

Define the Hahn-ordered free abelian group $C := \bigoplus_{q \in Q} \mathbb{Z} e_q$ with shift action $(f \cdot c)(q) := c(\pi(f)^{-1} q)$, and form the semidirect product

$$G := C \rtimes_\pi F.$$

1. **$G$ is bi-orderable:** The lexicographic positive cone $(c, f) \in P_G \iff 1 <_F f \lor (f = 1 \land c \in P_C)$ is conjugation-invariant because $P_C$ is invariant under the left-invariant shift action of $Q$.
2. **$C_{\mathrm{sub}} := C \times \{1\}$ is normal and relatively convex in $G$:** Between $(c_1, 1) \le_G (c_2, f) \le_G (c_3, 1)$, lexicographic comparison forces $f = 1$.
3. **$Z := C_G(C_{\mathrm{sub}}) = C \rtimes \ker(\pi)$ is normal and $R^{\ast}$-isolated in $G$:** Commuting with $(e_1, 1)$ forces $\pi(f) \cdot e_1 = e_1$, hence $\pi(f) = 1$, giving $G / Z \cong Q$. Projecting $\prod_{i=1}^n x_i g x_i^{-1} \in Z$ onto $Q$ forces $\pi(g_F) = 1$ since $Q$ is an $R^{\ast}$-group, so $g \in Z$.
4. **$Z$ is not relatively convex in $G$:** Any bi-order $(G, P')$ making $Z$ convex induces a bi-order positive cone $P_Q := \{q \in Q \setminus \{1\} : \exists f \in F,\, \pi(f) = q \land (0, f) \in P'\}$ on $Q$, contradicting that $Q$ is not bi-orderable.

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [Problem326Counterexample.lean](Problem326Counterexample.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (874 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Exact algebraic verification suite (Python stdlib only) |
| [paper/kokorin_problem_326.tex](paper/kokorin_problem_326.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Lean 4 Formalization (`Problem326Counterexample.lean`)

The main theorem `problem_3_26_refuted` unconditionally verifies the full counterexample construction `(Q, F, pi) -> (G, C)` in pure Lean 4 core (`v4.36.0`, zero external imports, zero custom axioms, zero banned tokens): given any `(LQ : LeftOrder Q)`, `(hR : RStar Q)`, `(hNBi : ¬ BiOrderable Q)`, `(OF : BiOrder F)`, and surjective homomorphism `pi : GroupHom F Q`, it constructs `SDP pi` and `SDP.CSub pi` and proves `BiOrderable (SDP pi)`, normality and `RelativelyConvex (SDP pi) (SDP.CSub pi)`, normality, `RStarIsolated`, `RootIsolated`, and `¬ RelativelyConvex (SDP pi) (Centralizer (SDP pi) (SDP.CSub pi))`. Concrete existence of `(Q, F, pi)` follows from the external literature cited above.

Exact `#print axioms` output (exit code `0`):

```text
'problem_3_26_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean Problem326Counterexample.lean

# 2. Run the exact Python verification suite (stdlib only)
python verify_all.py
```
