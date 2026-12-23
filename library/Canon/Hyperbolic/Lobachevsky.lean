/-
The Lobachevsky function.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Lobachevsky function

The Lobachevsky function `Λ(θ) = -∫_0^θ log |2 sin t| dt` expresses the volumes of ideal
hyperbolic tetrahedra: the tetrahedron with dihedral angles `α`, `β`, `γ` has volume
`Λ(α) + Λ(β) + Λ(γ)`, the regular one has volume `3 Λ(π/3)`, and the complement of the
figure-eight knot has volume `6 Λ(π/3)`.

## Main definitions

* `Hyperbolic.lobachevsky`: the Lobachevsky function `Λ`.
-/

namespace Hyperbolic

/-- The Lobachevsky function `Λ(θ) = -∫_0^θ log |2 sin t| dt` of a real number `θ`.  The integrand
is unbounded near the multiples of `π`, where the sine vanishes, but it is integrable.

See more: purcell-hyperbolic-knot-theory p.186
See more: murakami-intro-volume-conjecture p.19 -/
noncomputable def lobachevsky (θ : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t|

end Hyperbolic
