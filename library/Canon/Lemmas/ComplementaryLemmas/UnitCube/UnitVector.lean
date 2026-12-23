import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The unit tangent vector at the end of the interval

The unit tangent vector `1` at a point of `[0,1]` points from `0` to `1`. The chart at the end `1`
has its origin there, so it reads this vector as a negative number.

## Main results

* `ComplementaryLemmas.UnitCube.mfderiv_subtypeVal_one_apply`: the coordinate of a tangent vector at `1`.
* `ComplementaryLemmas.UnitCube.one_apply_neg`: the unit tangent vector at `1` has a negative coordinate.
-/

open Manifold

noncomputable section

namespace ComplementaryLemmas

namespace UnitCube

/-- At the end `1` of the interval, the inclusion into the line reads a tangent vector as the
opposite of its coordinate. -/
theorem mfderiv_subtypeVal_one_apply (w : TangentSpace (𝓡∂ 1) (1 : unitInterval)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 1 w =
      -(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) w := by
  set q : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have heq : (Subtype.val : unitInterval → ℝ) =ᶠ[nhds 1]
      ((fun v => 1 - q v) ∘ extChartAt (𝓡∂ 1) (1 : unitInterval)) := .of_forall fun z => by
    simp [q, Icc_chartedSpaceChartAt, IccRightChart_apply, modelWithCornersEuclideanHalfSpace]
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓡∂ 1) (1 : unitInterval)) 1 :=
    mdifferentiableAt_extChartAt (mem_chart_source _ 1)
  have h : (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡∂ 1) (1 : unitInterval)) 1
      w : EuclideanSpace ℝ (Fin 1)) = w := (DFunLike.congr_fun
    ((hasMFDerivAt_extChartAt (I := 𝓡∂ 1) (mem_chart_source _ 1)).mfderiv.trans
      (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ 1))) w).trans
    (tangentCoordChange_self (E := EuclideanSpace ℝ (Fin 1)) (I := 𝓡∂ 1)
      (mem_extChartAt_source 1))
  rw [heq.mfderiv_eq]
  refine (mfderiv_comp_apply _ (q.differentiableAt.const_sub 1).mdifferentiableAt hc w).trans ?_
  rw [mfderiv_eq_fderiv, fderiv_const_sub, q.fderiv]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => -q v) h

/-- The unit tangent vector at the end `1` of the interval, which points from `0` to `1`, has a
negative coordinate. -/
theorem one_apply_neg :
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval)) < 0 :=
  neg_pos.1 (lt_of_lt_of_eq one_pos
    ((mfderiv_subtypeVal_one_apply 1).symm.trans (mfderiv_subtypeVal_Icc_one 1)).symm)

end UnitCube

end ComplementaryLemmas
