import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Real.Sqrt

/-!
# Curvature of parametrised curves and surfaces

The curvature of a parametrised curve in a real inner product space, its signed version in an
oriented Euclidean plane, and the normal and principal curvatures of a parametrised surface.

## Main definitions

* `ParametrizedCurve.curvature γ t`: the curvature of the curve `γ` at the parameter `t`.
* `ParametrizedCurve.signedCurvature o γ t`: the signed curvature in an oriented plane.
* `ParametrizedSurface.normalCurvature X x n v`, `ParametrizedSurface.principalCurvatures X x n`:
  the normal curvature in a direction and the two principal curvatures.
-/

noncomputable section

open scoped RealInnerProductSpace

open Module

namespace ParametrizedCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The curvature at the parameter `t` of the curve parametrised by `γ : ℝ → E` in a real inner
product space `E`: the number `√(‖γ'‖² ‖γ''‖² - ⟪γ', γ''⟫²) / ‖γ'‖³`, where `γ'` and `γ''` are the
first and the second derivative of `γ` at `t`.  For a curve `γ = (x, y)` in the Euclidean plane
this is `|x' y'' - x'' y'| / (x'² + y'²) ^ (3 / 2)`.

See more: clay-harmonic-analysis-trace-formula p.282
Convention: the curve may lie in any real inner product space, the plane being the case of the source; the parametrisation is a function on all of `ℝ`, of which only the behaviour near `t` matters; where `γ` is not regular of class C² the value is the one that Mathlib's `deriv` (zero where there is no derivative) and division by zero (zero) give, so it is `0` where `γ'` vanishes at `t`. -/
def curvature (γ : ℝ → E) (t : ℝ) : ℝ :=
  √(‖deriv γ t‖ ^ 2 * ‖deriv (deriv γ) t‖ ^ 2 - ⟪deriv γ t, deriv (deriv γ) t⟫ ^ 2) /
    ‖deriv γ t‖ ^ 3

/-- The signed curvature at the parameter `t` of a curve in an oriented Euclidean plane: the
area form of the orientation on the first and second derivative of `γ` at `t`, divided by the
cube of the speed.  It is positive where the curve turns to the left. -/
def signedCurvature [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) (γ : ℝ → E)
    (t : ℝ) : ℝ :=
  o.areaForm (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3

end ParametrizedCurve

namespace ParametrizedSurface

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal curvature at the parameter `x` of the surface parametrised by `X`, in the
direction `v` of the parameter space and with respect to the normal vector `n`: the component
along `n / ‖n‖` of the acceleration of the curve `t ↦ X (x + t • v)` at `t = 0`, divided by the
square of its speed. -/
def normalCurvature (X : F → E) (x : F) (n : E) (v : F) : ℝ :=
  let c : ℝ → E := fun t ↦ X (x + t • v)
  ⟪deriv (deriv c) 0, n⟫ / (‖n‖ * ‖deriv c 0‖ ^ 2)

/-- The principal curvatures at the parameter `x` of the surface parametrised by `X`, with
respect to the normal vector `n`: the supremum and the infimum of the normal curvatures over
the non-zero directions of the parameter space. -/
def principalCurvatures (X : F → E) (x : F) (n : E) : ℝ × ℝ :=
  (⨆ v : {v : F // v ≠ 0}, normalCurvature X x n v,
    ⨅ v : {v : F // v ≠ 0}, normalCurvature X x n v)

end ParametrizedSurface

end
