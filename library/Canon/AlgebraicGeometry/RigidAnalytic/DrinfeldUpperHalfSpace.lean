import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Field

variable (k C : Type*) [Field k] [Field C] [Algebra k C]

variable {k} in
/-- The `k`-rational hyperplane `H_a = {[x₀ : ⋯ : x_{n-1}] | a₀x₀ + ⋯ + a_{n-1}x_{n-1} = 0}` of
`ℙ^{n-1}(C)` cut out by the linear form `a ∈ kⁿ` with coefficients in `k` (the whole space when
`a = 0`). The equation is tested on the representative `x.rep`; since it is homogeneous, the set
does not depend on the choice of representative.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Corollary 1.9, prose.
Catalogue: nt-def-drinfeld-s-upper-half-space. -/
def rationalHyperplane {n : ℕ} (a : Fin n → k) : Set (ℙ C (Fin n → C)) :=
  {x | ∑ i, algebraMap k C (a i) * x.rep i = 0}

/-- Drinfeld's upper half-space `Ω^n_k`, on `C`-points: the complement in `ℙ^{n-1}(C)` of all
`k`-rational hyperplanes `H_a`, `0 ≠ a ∈ kⁿ`. A point `[x]` lies in `Ω^n(C)` exactly when
`x₀, …, x_{n-1} ∈ C` are linearly independent over `k`. Here `k` is any field and `C` any field
extension (the sources: `k` finite over `ℚ_p` or a local field `F`, and `C = F̆`).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Corollary 1.9, prose.
Catalogue: nt-def-drinfeld-s-upper-half-space. -/
def drinfeldUpperHalfSpace (n : ℕ) : Set (ℙ C (Fin n → C)) :=
  (⋃ (a : Fin n → k) (_ : a ≠ 0), rationalHyperplane C a)ᶜ

/-- The `k`-rational points `ℙ^{n-1}(k) ⊆ ℙ^{n-1}(C)`: the points `[v₀ : ⋯ : v_{n-1}]` with a
representative having all coordinates in (the image of) `k`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1,
unnumbered.
Catalogue: nt-def-drinfeld-s-p-adic-upper-half-plane. -/
def rationalPoints (n : ℕ) : Set (ℙ C (Fin n → C)) :=
  {x | ∃ (v : Fin n → k) (hv : (fun i => algebraMap k C (v i)) ≠ 0), mk C _ hv = x}

/-- Drinfeld's `p`-adic upper half-plane `Ω_2 = ℙ¹ ∖ ℙ¹(k)`, on `C`-points: the points of
`ℙ¹(C)` which are not `k`-rational, so that `ℙ¹(C) = ℙ¹(k) ⊔ Ω_2(C)`. The source takes `k = ℚ_p`
(the flag variety of `GSp₂ = GL₂`); here `k` is any field and `C` any field extension.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1,
unnumbered.
Catalogue: nt-def-drinfeld-s-p-adic-upper-half-plane. -/
def drinfeldUpperHalfPlane : Set (ℙ C (Fin 2 → C)) :=
  (rationalPoints k C 2)ᶜ

end Field

section Normed

variable (k C : Type*) [NormedField k] [NormedField C] [NormedAlgebra k C]

/-- The standard affinoid piece `Ω^n_{≥ r}` of Drinfeld's upper half-space over a normed field
extension `C / k`: the points `[x] ∈ ℙ^{n-1}(C)` with `|∑ aᵢ xᵢ| ≥ r · ‖a‖ · ‖x‖` for every
`a ∈ kⁿ` (sup norms on `kⁿ` and `Cⁿ`; the inequality is homogeneous in `x`, so it may be tested on
`x.rep`). For `r > 0` this lies inside `Ω^n(C)`; for `k` finite over `ℚ_p` with uniformiser `π`
the sets `Ω^n_{≥ |π|^m}`, `m ≥ 0`, are the affinoids of the admissible exhaustion of `Ω^n`
(Schneider–Stuhler).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Corollary 1.9, prose.
Catalogue: nt-def-drinfeld-s-upper-half-space. -/
def drinfeldUpperHalfSpaceLevel (n : ℕ) (r : ℝ) : Set (ℙ C (Fin n → C)) :=
  {x | ∀ a : Fin n → k, r * (‖a‖ * ‖x.rep‖) ≤ ‖∑ i, algebraMap k C (a i) * x.rep i‖}

end Normed

end Projectivization
