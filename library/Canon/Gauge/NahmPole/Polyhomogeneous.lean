/-
Functions that are polyhomogeneous at the boundary `y = 0`.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Polyhomogeneity at the boundary

In coordinates `(x, y)` with `y ≥ 0` a function is polyhomogeneous at `y = 0` when it is smooth
where `y > 0` and, near the boundary, is approximated to every order, together with all its
derivatives along `y ∂_y` and `∂ₓ`, by sums of terms `y^γ (log y)^p` with smooth coefficients,
the pairs `(γ, p)` ranging over an index set.

## Main definition

* `KapustinWitten.IsPolyhomogeneousOn S f`: `f` is polyhomogeneous at `y = 0` on `S`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated derivative along `∂₀, ∂₁, ∂₂` and `y ∂_y`, the head of the list acting last. -/
def conormalDeriv : List (Fin 4) → (Coord → E) → Coord → E
  | [], f => f
  | μ :: l, f => fun z =>
      (if μ = 3 then z 3 else 1) • fderiv ℝ (conormalDeriv l f) z (Pi.single μ 1)

/-- The term of the exponent `q = (γ, p)` with the coefficient `a + i b`: the real part of
`y^γ (log y)^p (a + i b)`, with `a` and `b` evaluated at the tangential coordinates. -/
def expansionTerm (q : ℂ × ℕ) (c : (Fin 3 → ℝ) → E × E) (z : Coord) : E :=
  (z 3 ^ q.1.re * Real.log (z 3) ^ q.2) •
    (Real.cos (q.1.im * Real.log (z 3)) • (c (Fin.init z)).1 -
      Real.sin (q.1.im * Real.log (z 3)) • (c (Fin.init z)).2)

/-- The function `f` of the coordinates `(x, y)`, with values in a real normed space, is
**polyhomogeneous at `y = 0`** on the set `S`, which is open in `y ≥ 0`: it is smooth where
`y > 0`, and there are an index set of exponents `(γ, p)`, with only finitely many below each
value of `Re γ`, and coefficients smooth in `x` on the boundary part of `S`, such that for every
`M` the difference of `f` and the terms with `Re γ ≤ M`, with each of its derivatives along
`y ∂_y` and `∂ₓ`, is `O(y^M)` near each boundary point of `S`.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: a real function has the real parts of `y^γ (log y)^p (a + i b)` as terms; the remainder is bounded by `C y^M` for every `M`, which is the bound by the next term; uniformly near each boundary point; the case of `M` below all exponents is conormality. -/
def IsPolyhomogeneousOn (S : Set Coord) (f : Coord → E) : Prop :=
  (∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) ∧
  ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
  ∃ (I : Set (ℂ × ℕ)) (c : ℂ × ℕ → (Fin 3 → ℝ) → E × E),
    (∀ M : ℝ, {q ∈ I | q.1.re ≤ M}.Finite) ∧
    (∀ q ∈ I, ContDiffOn ℝ ∞ (c q) {x | (Fin.snoc x 0 : Coord) ∈ S}) ∧
    ∀ M : ℝ, ∀ l : List (Fin 4), ∀ z₀ ∈ S, z₀ 3 = 0 → ∃ C : ℝ, ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀,
      ‖conormalDeriv l
          (fun w => f w - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ M}, expansionTerm q (c q) w) z‖ ≤ C * z 3 ^ M

end KapustinWitten

end
