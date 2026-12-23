import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.DefectTQFT.AGS.StrandClosing

/-!
# The reversed loop

The closing of a strand does not depend on the dual of its object.  Hence the closed strand of
the dual object with the operators of a loop is the closed strand of the object with the inverse
operators: the loop read backwards.

## Main results

* `DefectTQFT.strandTrace_eq_of_pairing`: the closing with any dual.
* `DefectTQFT.strandTrace_rightDual`: the reversal.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {W : C}

/-- A closed strand, computed with any dual of its object. -/
theorem strandTrace_eq_of_pairing {X Y : C} [ExactPairing X Y] (h : X ⊗ W ⟶ X ⊗ W) :
    strandTrace θ X h = (λ_ W).inv ≫ (η_ X Y ≫ θ.hom.app X ▷ Y ≫ (β_ X Y).hom) ▷ W ≫
      (α_ Y X W).hom ≫ Y ◁ h ≫ (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom := by
  obtain ⟨f, hη, hε⟩ : ∃ f : Y ⟶ (Xᘁ : C), η_ X Y ≫ X ◁ f = η_ X (Xᘁ : C) ∧
      f ▷ X ≫ ε_ X (Xᘁ : C) = ε_ X Y := by
    let d : HasRightDual X := ⟨Y⟩
    refine ⟨@rightAdjointMate C _ _ X X (RightRigidCategory.rightDual X) d (𝟙 X), ?_, ?_⟩
    · have e := @coevaluation_comp_rightAdjointMate C _ _ X X (RightRigidCategory.rightDual X) d
        (𝟙 X)
      simp only [id_whiskerRight, Category.comp_id] at e
      exact e
    · have e := @rightAdjointMate_comp_evaluation C _ _ X X (RightRigidCategory.rightDual X) d
        (𝟙 X)
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
      exact e
  obtain ⟨t, ht⟩ : ∃ t : X ⟶ X, t = θ.hom.app X := ⟨_, rfl⟩
  suffices key : (λ_ W).inv ≫ (η_ X (Xᘁ : C) ≫ t ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ▷ W ≫
      (α_ (Xᘁ : C) X W).hom ≫ dualEval X h =
      (λ_ W).inv ≫ (η_ X Y ≫ t ▷ Y ≫ (β_ X Y).hom) ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ h ≫
        (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom by
    subst ht
    exact key
  rw [dualEval_eq, ← hη, ← hε]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (X ◁ f), whisker_exchange, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc (X ◁ f), braiding_naturality_right, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  simp only [associator_naturality_left_assoc]

/-- The inverse operator at an object, read off the operator at its dual. -/
theorem dualEval_inv_of_isActionFamily {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ)
    (V : C) [IsIso (φ V)] :
    dualEval V (inv (φ V)) = conjLeft V (φ (Vᘁ : C)) ≫ (α_ (Vᘁ : C) V W).inv ≫
      ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom := by
  have hε := hφ.natural (ε_ V (Vᘁ : C))
  rw [hφ.unit, Category.comp_id, hφ.tensor] at hε
  have e := congrArg (fun m => (α_ (Vᘁ : C) V W).inv ≫ m ≫ (λ_ W).hom) hε
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at e
  rw [← cancel_epi ((Vᘁ : C) ◁ φ V), ← e, whiskerLeft_dualEval, IsIso.hom_inv_id, dualEval_eq]
  simp

/-- **The reversed loop.** -/
theorem strandTrace_rightDual (hθ : IsRibbon θ) {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    (hφ : IsActionFamily φ) (V : C) [IsIso (φ V)] :
    strandTrace θ (Vᘁ : C) (φ (Vᘁ : C)) = strandTrace θ V (inv (φ V)) := by
  let swap : ExactPairing (Vᘁ : C) V :=
    @exactPairing_swap C _ _ (reverseBraiding C) V (Vᘁ : C) _
  have hη : @ExactPairing.coevaluation C _ _ (Vᘁ : C) V swap =
      η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom := rfl
  have hε : @ExactPairing.evaluation C _ _ (Vᘁ : C) V swap =
      (β_ (Vᘁ : C) V).inv ≫ ε_ V (Vᘁ : C) := rfl
  rw [@strandTrace_eq_of_pairing C _ _ _ _ θ W (Vᘁ : C) V swap, hη, hε, strandTrace, twistedCup,
    dualEval_inv_of_isActionFamily hφ V, conjLeft]
  obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : (Vᘁ : C) ⟶ (Vᘁ : C), t' = θ.hom.app (Vᘁ : C) := ⟨_, rfl⟩
  have hc : η_ V (Vᘁ : C) ≫ V ◁ t' = η_ V (Vᘁ : C) ≫ t ▷ (Vᘁ : C) := by
    rw [show t' = rightAdjointMate t by subst ht ht'; exact (hθ.2 V).symm,
      coevaluation_comp_rightAdjointMate]
  suffices key : (λ_ W).inv ≫ ((η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ t' ▷ V ≫
      (β_ (Vᘁ : C) V).hom) ▷ W ≫ (α_ V (Vᘁ : C) W).hom ≫ V ◁ φ (Vᘁ : C) ≫
      (α_ V (Vᘁ : C) W).inv ≫ ((β_ (Vᘁ : C) V).inv ≫ ε_ V (Vᘁ : C)) ▷ W ≫ (λ_ W).hom =
      (λ_ W).inv ≫ (η_ V (Vᘁ : C) ≫ t ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ▷ W ≫
        (α_ (Vᘁ : C) V W).hom ≫ ((α_ (Vᘁ : C) V W).inv ≫ (β_ (Vᘁ : C) V).hom ▷ W ≫
          (α_ V (Vᘁ : C) W).hom ≫ V ◁ φ (Vᘁ : C) ≫ (α_ V (Vᘁ : C) W).inv ≫
            (β_ (Vᘁ : C) V).inv ▷ W ≫ (α_ (Vᘁ : C) V W).hom) ≫
          (α_ (Vᘁ : C) V W).inv ≫ ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom by
    subst ht ht'
    exact key
  have hcup : (η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ t' ▷ V ≫ (β_ (Vᘁ : C) V).hom =
      (η_ V (Vᘁ : C) ≫ t ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ (β_ (Vᘁ : C) V).hom := by
    simp only [Category.assoc, ← braiding_naturality_right_assoc, reassoc_of% hc]
  simp only [hcup, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

end DefectTQFT
