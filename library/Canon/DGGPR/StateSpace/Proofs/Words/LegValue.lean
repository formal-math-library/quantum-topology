import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.DGGPR.StateSpace.Proofs.Words.Coaction
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation

/-!
# The bichrome coupons through the coaction

The structure morphisms of the coend and of its dual, the end, are the coaction of the coend on a
strand, closed by duality.

## Main results

* `DGGPR.whiskerLeft_coaction_evaluation`: the legs of the coend.
* `DGGPR.endLeg_eq`: the legs of the end.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon Canon.RibbonCategory TensorCat

noncomputable section

namespace DGGPR

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}

/-- A strand with the coaction that closes with its dual is a leg of the coend. -/
theorem whiskerLeft_coaction_evaluation (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (X : C) :
    (Xᘁ : C) ◁ coaction j X ⊗≫ ε_ X (Xᘁ : C) ▷ F ⊗≫ 𝟙 F = j X := by
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ (((Xᘁ : C) ⊗ X) ◁ j X ≫ ε_ X (Xᘁ : C) ▷ F)) ⊗≫
        𝟙 _ := by rw [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ▷ X ⊗≫ j X := by
      rw [whisker_exchange]; monoidal
    _ = j X := by rw [coevaluation_evaluation'']; monoidal

/-- The coaction is natural. -/
theorem coaction_naturality {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (hj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ j X = (Yᘁ : C) ◁ f ≫ j Y) {A B : C} (f : A ⟶ B) :
    coaction j A ≫ f ▷ F = f ≫ coaction j B := by
  calc
    _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ A ⊗≫ (A ◁ j A ≫ f ▷ F) := by
      rw [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ≫ f ▷ (Aᘁ : C)) ▷ A ⊗≫ B ◁ j A := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ B (Bᘁ : C) ▷ A ⊗≫ B ◁ ((fᘁ) ▷ A ≫ j A) := by
      rw [← coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ B (Bᘁ : C) ▷ A ≫ (B ⊗ (Bᘁ : C)) ◁ f) ⊗≫ B ◁ j B := by
      rw [hj]; monoidal
    _ = f ≫ coaction j B := by
      rw [← whisker_exchange, coaction]; monoidal

section LeftDual

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- A strand that closes with its left dual is a leg of the coend in the other form. -/
theorem whiskerLeft_coaction_leftDual (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (X : C) :
    X ◁ coaction j (ᘁX : C) ⊗≫ ε_ (ᘁX : C) X ▷ F ⊗≫ 𝟙 F = toLeftCoendLeg j X := by
  have h : (rightDualOfLeftDualIso X).inv = 𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) ⊗≫
      ε_ (ᘁX : C) X ▷ ((ᘁX : C)ᘁ : C) ⊗≫ 𝟙 _ := by
    change (ρ_ _).inv ≫ _ ◁ η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) ≫ _ ◁ (𝟙 (ᘁX : C)) ▷ _ ≫ (α_ _ _ _).inv ≫
      ε_ (ᘁX : C) X ▷ _ ≫ (λ_ _).hom = _
    monoidal
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) ▷ (ᘁX : C) ⊗≫
        ((X ⊗ (ᘁX : C)) ◁ j (ᘁX : C) ≫ ε_ (ᘁX : C) X ▷ F) ⊗≫ 𝟙 F := by
      rw [coaction]; monoidal
    _ = (𝟙 _ ⊗≫ X ◁ η_ (ᘁX : C) ((ᘁX : C)ᘁ : C) ⊗≫
      ε_ (ᘁX : C) X ▷ ((ᘁX : C)ᘁ : C) ⊗≫ 𝟙 _) ▷ (ᘁX : C) ≫ j (ᘁX : C) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← h, toLeftCoendLeg]

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The dual of `X` as the chosen left dual of `X`. -/
def dualToLeftDual (X : C) : (Xᘁ : C) ⟶ (ᘁX : C) :=
  (leftDualIso (leftExactPairing X) (LeftRigidCategory.leftDual X).exact).hom

/-- The dual and the chosen left dual have the same evaluation. -/
theorem whiskerLeft_dualToLeftDual_evaluation (X : C) :
    X ◁ dualToLeftDual X ≫ ε_ (ᘁX : C) X = leftEvaluation X := by
  have h := @leftAdjointMate_comp_evaluation C _ _ X X (LeftRigidCategory.leftDual X)
    (@HasLeftDual.mk C _ _ X (Xᘁ : C) (leftExactPairing X)) (𝟙 X)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at h
  exact h

/-- The dual and the chosen left dual have the same coevaluation. -/
theorem coevaluation_dualToLeftDual (X : C) :
    leftCoevaluation X ≫ dualToLeftDual X ▷ X = η_ (ᘁX : C) X := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ X X (LeftRigidCategory.leftDual X)
    (@HasLeftDual.mk C _ _ X (Xᘁ : C) (leftExactPairing X)) (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  rw [← leftExactPairing_coevaluation]
  exact h

/-- A strand that closes with its dual on the other side is a leg of the coend in the other form. -/
theorem whiskerLeft_coaction_leftEvaluation {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hi : IsDualCoend (𝟭 C) F i) (X : C) :
    X ◁ coaction (toRightCoendLeg i) (Xᘁ : C) ⊗≫ leftEvaluation X ▷ F ⊗≫ 𝟙 F =
      X ◁ dualToLeftDual X ≫ i X := by
  have h := whiskerLeft_coaction_leftDual (toRightCoendLeg i) X
  rw [toLeftCoendLeg_toRightCoendLeg hi.1] at h
  calc
    _ = X ◁ (coaction (toRightCoendLeg i) (Xᘁ : C) ≫ dualToLeftDual X ▷ F) ⊗≫
        ε_ (ᘁX : C) X ▷ F ⊗≫ 𝟙 F := by
      rw [← whiskerLeft_dualToLeftDual_evaluation]; monoidal
    _ = X ◁ dualToLeftDual X ≫ (X ◁ coaction (toRightCoendLeg i) (ᘁX : C) ⊗≫
        ε_ (ᘁX : C) X ▷ F ⊗≫ 𝟙 F) := by
      rw [coaction_naturality (dinatural_toRightCoendLeg hi.1)]; monoidal
    _ = _ := by rw [h]

end LeftDual

/-- The legs of the end pair with the objects as those of the coend do. -/
theorem endLeg_comp_evaluation (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (X : C) :
    endLeg i X ▷ (X ⊗ (ᘁX : C)) ≫ ε_ (X ⊗ (ᘁX : C)) (X ⊗ (Xᘁ : C)) =
      (Fᘁ : C) ◁ i X ≫ ε_ F (Fᘁ : C) := by
  have h := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation (X := X ⊗ (ᘁX : C))
    HasRightDual.exact (ExactPairing.tensor (X₁ := X) (X₂ := (ᘁX : C)) (Y₁ := Xᘁ) (Y₂ := X))
  rw [endLeg, comp_whiskerRight, Category.assoc, rightDualTensorIso, h,
    rightAdjointMate_comp_evaluation]

/-- The legs of the end turn those of the coend. -/
theorem endLeg_eq_turn (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (X : C) :
    𝟙 _ ⊗≫ (Fᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ (Fᘁ : C) ◁ X ◁ η_ (ᘁX : C) X ▷ (Xᘁ : C) ⊗≫
      ((Fᘁ : C) ◁ i X ≫ ε_ F (Fᘁ : C)) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ = endLeg i X := by
  rw [← endLeg_comp_evaluation, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ((Fᘁ : C) ◁ (η_ X (Xᘁ : C) ⊗≫ X ◁ η_ (ᘁX : C) X ▷ (Xᘁ : C) ⊗≫
          𝟙 ((X ⊗ (ᘁX : C)) ⊗ (X ⊗ (Xᘁ : C)))) ≫ endLeg i X ▷ _) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (ᘁX : C) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
          ε_ (ᘁX : C) X ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = endLeg i X ⊗≫ X ◁ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
        X ◁ ((Xᘁ ⊗ X) ◁ η_ (ᘁX : C) X ≫ ε_ X (Xᘁ : C) ▷ ((ᘁX : C) ⊗ X)) ▷ (Xᘁ : C) ⊗≫
          ε_ (ᘁX : C) X ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = endLeg i X ⊗≫ X ◁ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫
        (X ◁ η_ (ᘁX : C) X ⊗≫ ε_ (ᘁX : C) X ▷ X) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_evaluation'', coevaluation_evaluation'']; monoidal

/-- **The legs of the end through the coaction**: two minima, the coaction on the strand that comes
down between them, a maximum and the evaluation of `F`. -/
theorem endLeg_eq [BraidedCategory C] [Canon.RibbonCategory C] {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hi : IsDualCoend (𝟭 C) F i) (X : C) :
    𝟙 _ ⊗≫ (Fᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ (Fᘁ : C) ◁ X ◁ leftCoevaluation X ▷ (Xᘁ : C) ⊗≫
      ((Fᘁ : C) ◁ (X ◁ coaction (toRightCoendLeg i) (Xᘁ : C) ⊗≫ leftEvaluation X ▷ F ⊗≫ 𝟙 F) ≫
        ε_ F (Fᘁ : C)) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ = endLeg i X := by
  rw [whiskerLeft_coaction_leftEvaluation hi, ← endLeg_eq_turn]
  calc
    _ = 𝟙 _ ⊗≫ (Fᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
        (Fᘁ : C) ◁ X ◁ (leftCoevaluation X ≫ dualToLeftDual X ▷ X) ▷ (Xᘁ : C) ⊗≫
        ((Fᘁ : C) ◁ i X ≫ ε_ F (Fᘁ : C)) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [coevaluation_dualToLeftDual]

end DGGPR

end
