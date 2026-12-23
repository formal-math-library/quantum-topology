import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.TensorCat.SymmetricFrobenius

/-!
# The unit as a Δ-separable symmetric Frobenius algebra

For the pivotal structure of any twist the unit is Δ-separable symmetric.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The unit is Δ-separable symmetric for the pivotal structure of a twist. -/
theorem isDeltaSeparableSymmetric_tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    letI := twistPivotal θ h
    IsDeltaSeparableSymmetric (𝟙_ C) := by
  let _ := twistPivotal θ h
  have hc : coevaluationPivotal (𝟙_ C) = coevaluationTwisted θ (𝟙_ C) := by
    refine (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ
      (PivotalCategoryB.pivotalIso (𝟙_ C)) rfl).trans ?_
    refine (@Pivotal.twistedSwap_coevaluation _ _ _ _ _ _
      (RightRigidCategory.rightDual (𝟙_ C)).exact (θ.app (𝟙_ C))).trans ?_
    have hi : θ.inv.app (𝟙_ C) = 𝟙 _ := by
      have := θ.hom_inv_id_app (𝟙_ C)
      rw [h.app_unit] at this
      exact (Category.id_comp _).symm.trans this
    simp [hi, coevaluationTwisted, h.app_unit, braiding_tensorUnit_left,
      braiding_inv_tensorUnit_right]
  refine ⟨(λ_ (𝟙_ C)).inv_hom_id, ?_⟩
  have h' : pairingMapPivotal (𝟙_ C) ε[𝟙_ C] = pairingMapLeft (𝟙_ C) θ ε[𝟙_ C] := by
    rw [pairingMapPivotal, pairingMapLeft, hc]
  rw [h']
  refine (SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing θ _ _).2 ?_
  simp [mul_def, h.app_unit, unitors_inv_equal]

end DefectTQFT.RTDefect

end
