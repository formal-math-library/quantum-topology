/-
The half-turn of the solid torus model preserves its orientation.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# The half-turn of the solid torus model

Reversing the core of the solid torus model `ℝ × ℂ` together with conjugating its disc is a
linear map of positive determinant.

## Main results

* `Export.SphereGluing.preservesAt_flipCLE`
-/

open scoped Manifold ContDiff
open Knot Manifold3

namespace Export.SphereGluing

/-- The half-turn of the solid torus model preserves its orientation. -/
theorem preservesAt_flipCLE (b : Bool) (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (Tube.flipCLE b) x := by
  cases b
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(Tube.flipCLE false).fderiv]
    show (0 : ℝ) < LinearMap.det (LinearMap.id : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
    rw [LinearMap.det_id]
    exact one_pos
  · have : (Tube.flipCLE true : ℝ × ℂ → ℝ × ℂ) = angleChange (-1) 0 0 (-1) :=
      funext fun p => by rw [angleChange_neg_one_neg_one]; rfl
    rw [this]
    exact preservesAt_angleChange (by norm_num) x

end Export.SphereGluing
