/-
The two models of the Gluck criterion as closed bordisms.
-/
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Lemmas.Bordism.GluckCriterion.SumExists

/-!
# `S² × S²` and `CP² # CP̄²` as closed bordisms with two tubes

Both closed models are covered by two tubes of spheres, glued by the identity and by the Gluck
twist.

## Main results

* `BordismB.exists_sphereProductTubes`: a closed model of `S² × S²` with its tubes.
* `BordismB.exists_projectivePlanesTubes`: a closed sum of the two oriented projective planes
  with its tubes and sum data.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Kirby Kirby.ProjectivePlane

/-- A closed bordism diffeomorphic to `S² × S²` is glued from two tubes by the identity. -/
theorem exists_sphereProductTubes :
    ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (F₁ F₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
        S.carrier),
      S.orientation.Preserves
        ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ ∧
      Manifold.IsTwoTubeModel Prod.fst S.orientation F₁ F₂ := by
  obtain ⟨S, ψ, hψ⟩ := exists_sphereProductModel
  exact ⟨S, ψ, _, _, hψ, Manifold.isTwoTubeModel_sphereProduct.map ψ.symm hψ.diffeomorph_symm⟩

/-- A closed sum of the projective plane with its reverse is glued from two tubes by the Gluck
twist. -/
theorem exists_projectivePlanesTubes :
    ∃ (B : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      (i₁ : EuclideanSpace ℝ (Fin 4) →
        (projectivePlaneModel ProjectivePlane.orientation).carrier)
      (i₂ : EuclideanSpace ℝ (Fin 4) →
        (projectivePlaneModel (-ProjectivePlane.orientation)).carrier)
      (j₁ : (projectivePlaneModel ProjectivePlane.orientation).carrier → B.carrier)
      (j₂ : (projectivePlaneModel (-ProjectivePlane.orientation)).carrier → B.carrier)
      (F₁ F₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
        B.carrier),
      IsSumData stdOrientation (projectivePlaneModel (-ProjectivePlane.orientation))
        (projectivePlaneModel ProjectivePlane.orientation) B i₁ i₂ j₁ j₂ ∧
      Manifold.IsTwoTubeModel (fun p => (gluckTwist p).1) B.orientation F₁ F₂ := by
  let ψ₁ := projectivePlaneModelDiffeo ProjectivePlane.orientation
  let ψ₂ := projectivePlaneModelDiffeo (-ProjectivePlane.orientation)
  have hball : ∀ o, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞
        ((projectivePlaneModelDiffeo o).symm ∘ chartInv 2) ∧
      Injective ((projectivePlaneModelDiffeo o).symm ∘ chartInv 2) := fun o =>
    ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 2 x)
        ((projectivePlaneModelDiffeo o).symm.isLocalDiffeomorph _),
      (projectivePlaneModelDiffeo o).symm.injective.comp
        (LeftInverse.injective (chartFun_chartInv 2))⟩
  have hd : ∀ o x, MDifferentiableAt (𝓡 4) (𝓡∂ 4) (projectivePlaneModelDiffeo o).symm x :=
    fun o _ => (projectivePlaneModelDiffeo o).symm.contMDiff.mdifferentiableAt (by simp)
  have hc : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv 2) x := fun _ =>
    (contMDiff_chartInv 2).mdifferentiableAt (by simp)
  obtain ⟨B, j₁, j₂, h⟩ := exists_isSumData (o := stdOrientation)
    (W := projectivePlaneModel ProjectivePlane.orientation)
    (S := projectivePlaneModel (-ProjectivePlane.orientation))
    (hball _).1 (hball _).2 (hball _).1 (hball _).2
    (fun x => Manifold.Orientation.PreservesAt.comp
      ((preserves_projectivePlaneModelDiffeo _).diffeomorph_symm _) (preservesAt_chartInv 2 x)
      (hd _ _) (hc x))
    (fun x => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_left_iff.1
        ((preserves_projectivePlaneModelDiffeo _).diffeomorph_symm _))
      (preservesAt_chartInv 2 x) (hd _ _) (hc x))
  obtain ⟨F₁, F₂, hF⟩ := h.exists_isTwoTubeModel ψ₁ ψ₂ (preserves_projectivePlaneModelDiffeo _)
  exact ⟨B, _, _, j₁, j₂, F₁, F₂, h, hF⟩

end BordismB
