/-
Indicial roots of the linearised Kapustin–Witten equations at a knot in the boundary.
-/
import Canon.Gauge.NahmPole.Knot.Model

/-!
# Indicial roots at a knot

Along a straight knot in the boundary of the half space the gauge-fixed linearisation at a model
solution has degree `-1` and does not depend on the coordinate along the knot.  The rates at which
its solutions grow or decay at the knot are the degrees of its homogeneous solutions that do not
depend on that coordinate either.

## Main definitions

* `FurtherNotions.NahmPole.IsKnotIndicialRoot G t H A Φ γ`: `γ` is such a degree for the model solution
  `(A, Φ)` of the label `H`.
-/

open KapustinWitten Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

noncomputable section

namespace FurtherNotions.NahmPole

/-- The complex number `γ` is an **indicial root at a knot** of the gauge-fixed linearisation of the
Kapustin–Witten equations at the model solution `(A, Φ)` of the label `H`: the linearised equations
have a solution `(a, ϕ) ≠ 0` on the half space `y > 0`, with values in the complexified Lie algebra,
that does not depend on the coordinate `x⁰` along the knot, has degree `γ` under scaling, so is `R ^
γ` times a function of the direction, and is bounded near each boundary point off the knot. Bounded
there may be replaced by: in `y ^ (λ + 1/2) L²`, for any `λ` between the roots `-1` and `1` at the
boundary (`FurtherNotions.NahmPole.isKnotIndicialRoot_iff_memLp`).

See more: standard textbooks
Convention: these are the roots at the knot, not those at the boundary off it (`FurtherTheorems.NahmPole.IsIndicialRoot`); next to `0` the latter are `-1` and `1`, so bounded there is the same as square integrable with a weight between them; components of one-forms in the coordinates `(x⁰, x¹, x², y)`, `R` the distance to the knot. -/
def IsKnotIndicialRoot {n : Type*} [Fintype n] [DecidableEq n] (G : Submonoid (Matrix n n ℂ))
    (t : Fin 3 → Matrix n n ℂ) (H : Matrix n n ℂ) (A Φ : Coord → Fin 4 → Matrix n n ℂ) (γ : ℂ) :
    Prop :=
  IsModelKnotSolution G t H A Φ ∧ ∃ a ϕ : Coord → Fin 4 → Matrix n n ℂ,
    (∃ z : Coord, 0 < z 3 ∧ (a z, ϕ z) ≠ 0) ∧
    (∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
      (∀ μ, a z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
        ϕ z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
      jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
      (∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z) ∧
      ∀ c : ℝ, 0 < c → a (c • z) = (c : ℂ) ^ γ • a z ∧ ϕ (c • z) = (c : ℂ) ^ γ • ϕ z) ∧
    ∀ z : Coord, z 3 = 0 → ![z 1, z 2] ≠ 0 →
      ∃ C : ℝ, ∀ᶠ w in 𝓝[{w | 0 < w 3}] z, ‖a w‖ ≤ C ∧ ‖ϕ w‖ ≤ C

end FurtherNotions.NahmPole

end
