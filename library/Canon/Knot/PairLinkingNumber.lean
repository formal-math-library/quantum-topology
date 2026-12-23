/-
The linking number of two closed curves in Euclidean 3-space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linking number of two curves

An oriented closed curve in `ℝ³` is given here by a parametrization `ℝ → ℝ³` of period `2π`, which
need not be injective.

## Main definitions

* `Knot.lk A B`: the linking number `lk(A, B)` of two closed curves `A` and `B` that do not meet,
  by the integral formula of Gauss.
-/

noncomputable section

namespace Knot

/-- The linking number `lk(A, B)` of two oriented smooth closed curves `A` and `B` in `ℝ³` that do
not meet, each given by a parametrization of period `2π`: the integer nearest to the integral of
Gauss `(1 / 4π) ∫₀^{2π} ∫₀^{2π} det (A(s) - B(t), A'(s), B'(t)) / |A(s) - B(t)|³ dt ds`.  For such
curves the integral is `4π` times an integer, so that nothing is lost in taking the nearest
integer, and that integer is the number of points, counted with signs, in which a disc spanned by
`A` meets `B`, whatever the disc; moreover `lk(A, B) = lk(B, A)`.

See more: standard textbooks
Convention: curves are maps `ℝ → ℝ³` of period `2π`, oriented by the parameter; `lk` is defined by Gauss's integral: for disjoint smooth closed curves it is the signed count of the passage, for other maps the integer nearest to the integral over `4π`; `(cos t, sin t, 0)`, `(1 + cos t, 0, sin t)` give `-1`. -/
def lk (A B : ℝ → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  round ((∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
    Matrix.det (Matrix.of ![⇑(A s - B t), ⇑(deriv A s), ⇑(deriv B t)]) / ‖A s - B t‖ ^ 3) /
      (4 * Real.pi))

end Knot
