/-
The projection of a hyperbolic manifold in the coordinates `(x, y, log t)`.
-/
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Riemannian.Geometrisation.HoroProjection

/-!
# The projection of a hyperbolic manifold in the coordinates `(x, y, log t)`

## Main results

* `Checks.ChernSimonsMetric.contMDiff_proj_logChart`: the projection is smooth.
* `Checks.ChernSimonsMetric.inner_mfderiv_proj_logChart`: it pulls the metric back to the metric
  `(dx² + dy²) / t² + (d log t)²`.
-/

open Hyperbolic Hyperbolic.CoordinateModels
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

/-- Horospherical coordinates in terms of `(x, y, log t)`. -/
def toHoro : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[-y 2, y 0, y 1]
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun c y => by
        ext i
        fin_cases i <;> simp }

/-- The point with given coordinates. -/
theorem horo_symm_toHoro (y : EuclideanSpace ℝ (Fin 3)) :
    UpperHalfSpace.horo.symm (toHoro y) = logChart y := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  ext i
  fin_cases i <;> simp [logChart, UpperHalfSpace.horo_apply, toHoro]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
include hΦ

/-- The projection is smooth. -/
theorem contMDiff_proj_logChart : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => S.proj (logChart y) := by
  simp only [← horo_symm_toHoro]
  exact hΦ.proj_horo.1.comp toHoro.contDiff.contMDiff

/-- **The projection is a local isometry**. -/
theorem inner_mfderiv_proj_logChart (y a b : EuclideanSpace ℝ (Fin 3)) :
    h.inner (S.proj (logChart y)) (mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y a)
        (mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y b) =
      a 2 * b 2 + (a 0 * b 0 + a 1 * b 1) / Real.exp (y 2) ^ 2 := by
  have he : (fun y => S.proj (logChart y)) =
      (fun z => S.proj (UpperHalfSpace.horo.symm z)) ∘ toHoro :=
    funext fun y => congrArg S.proj (horo_symm_toHoro y).symm
  have hc := mfderiv_comp y ((hΦ.proj_horo.1 (toHoro y)).mdifferentiableAt (by simp))
    ((toHoro.contDiff.contMDiff (n := ∞) y).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, toHoro.fderiv] at hc
  rw [he, hc]
  refine (Riemannian.form_congr h.inner (congrFun he y) _ _).trans
    ((hΦ.proj_horo.2 (toHoro y) (toHoro a) (toHoro b)).trans ?_)
  rw [Riemannian.warpedMetric_apply]
  simp [toHoro, Real.exp_neg]
  field_simp
  ring

end Checks.ChernSimonsMetric

end
