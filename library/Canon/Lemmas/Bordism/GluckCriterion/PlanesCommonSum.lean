/-
A common sum of the two oriented projective planes.
-/
import Canon.Lemmas.Bordism.GluckCriterion.PlaneModel
import Canon.Lemmas.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.SumSwap

/-!
# A common sum of the two oriented planes

## Main results

* `BordismB.exists_common_projectivePlaneSum`: the planes of both orientations have a common sum,
  each with the other as the summand.
-/

open Function Metric Module
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **A common sum.**  A sum of the two oriented planes is a sum of each with the other. -/
theorem exists_common_projectivePlaneSum :
    ∃ V, IsInteriorSum (projectivePlaneModel (-ProjectivePlane.orientation))
        (projectivePlaneModel ProjectivePlane.orientation) V ∧
      IsInteriorSum (projectivePlaneModel ProjectivePlane.orientation)
        (projectivePlaneModel (-ProjectivePlane.orientation)) V := by
  obtain ⟨oC, hoC⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (ProjectivePlane.isLocalDiffeomorph_chartInv 2) ProjectivePlane.orientation
  let ψ := projectivePlaneModelDiffeo ProjectivePlane.orientation
  let φ := projectivePlaneModelDiffeo (-ProjectivePlane.orientation)
  have hc : Injective (ProjectivePlane.chartInv 2) :=
    LeftInverse.injective (ProjectivePlane.chartFun_chartInv 2)
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData (o := oC)
    (W := projectivePlaneModel ProjectivePlane.orientation)
    (S := projectivePlaneModel (-ProjectivePlane.orientation))
    (i₁ := ψ.symm ∘ ProjectivePlane.chartInv 2) (i₂ := φ.symm ∘ ProjectivePlane.chartInv 2)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (ProjectivePlane.isLocalDiffeomorph_chartInv 2 v)
      (ψ.symm.isLocalDiffeomorph _))
    (ψ.symm.injective.comp hc)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (ProjectivePlane.isLocalDiffeomorph_chartInv 2 v)
      (φ.symm.isLocalDiffeomorph _))
    (φ.symm.injective.comp hc)
    (fun v => Manifold.Orientation.PreservesAt.comp
      ((preserves_projectivePlaneModelDiffeo _).diffeomorph_symm _) (hoC v)
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      ((ProjectivePlane.isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp)))
    (fun v => Manifold.Orientation.PreservesAt.comp (o' := ProjectivePlane.orientation)
      (Manifold.Orientation.preservesAt_neg_left_iff.1
        ((preserves_projectivePlaneModelDiffeo _).diffeomorph_symm _)) (hoC v)
      (φ.symm.contMDiff.mdifferentiableAt (by simp))
      ((ProjectivePlane.isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp)))
  exact ⟨V, hV.isInteriorSum, hV.swap.isInteriorSum⟩

end BordismB
