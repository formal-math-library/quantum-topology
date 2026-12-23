/-
The loops and the twist values of the Kirby combination.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.KirbyCut
import Canon.DGGPR.Proofs.CuttingAlgebra
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.GaussSum
import Canon.TensorCat.CoendPairing

/-!
# Loops and twist values of the Kirby combination

A little arc followed by the leg of the coend is the element whose loop around an object is the
loop of its colour closed on the left, and whose value at the twist and the counit is the twisted
dimension.

## Main results

* `DefectTQFT.RT.arcLeg_loop`: the loop of a little arc.
* `DefectTQFT.RT.arcLeg_twist`: the value of a little arc at a twist and the counit.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.RT

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The little arc is the coevaluation of the twisted pairing. -/
theorem arcMorphism_eq (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    arcMorphism θ X = @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X) := by
  show (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (𝟙 (Xᘁ : C) ⊗ₘ θ.inv.app X) = _
  rw [id_tensorHom]
  rfl

/-- A little arc followed by its leg has for its loop the loop of its colour closed on the left. -/
theorem arcLeg_loop {A : C} {G : F ⊗ A ⟶ A}
    (hG : ∀ U : C, i U ▷ A ≫ G = 𝟙 _ ⊗≫
      U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A) (X : C) :
    (λ_ A).inv ≫ (arcMorphism θ X ≫ TensorCat.toRightCoendLeg i X) ▷ A ≫ G =
      @Pivotal.encircleLeft C _ _ _ X (Xᘁ : C) _ (TensorCat.twistedPairing θ X) A := by
  let _ := TensorCat.twistedPairing θ X
  let e := TensorCat.leftDualOfRightDualIso X
  have he : (Xᘁ : C) ◁ e.inv ≫ ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    rw [← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have hnat : e.inv ▷ A ≫ Pivotal.monodromy (ᘁ(Xᘁ : C) : C) A =
      Pivotal.monodromy X A ≫ e.inv ▷ A := Pivotal.monodromy_naturality_left _ _
  rw [arcMorphism_eq, TensorCat.toRightCoendLeg, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc, hG]
  dsimp only [Pivotal.encircleLeft, Pivotal.leftPartialTrace]
  calc _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) X ▷ A ⊗≫
        (Xᘁ : C) ◁ (e.inv ▷ A ≫ Pivotal.monodromy (ᘁ(Xᘁ : C) : C) A) ⊗≫
          ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) ▷ A ⊗≫ 𝟙 A := by
        simp only [Pivotal.monodromy]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) X ▷ A ⊗≫ (Xᘁ : C) ◁ Pivotal.monodromy X A ⊗≫
          ((Xᘁ : C) ◁ e.inv ≫ ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C)) ▷ A ⊗≫ 𝟙 A := by
        rw [hnat]
        monoidal
    _ = _ := by
        rw [he]
        monoidal

/-- A little arc followed by its leg, an endomorphism of the coend and the counit. -/
theorem arcLeg_comp {ε : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {X : C}
    {N : F ⟶ F} {f : X ⟶ X} (hN : i (Xᘁ : C) ≫ N = (fᘁ) ▷ _ ≫ i (Xᘁ : C)) :
    (arcMorphism θ X ≫ TensorCat.toRightCoendLeg i X) ≫ N ≫ ε =
      arcMorphism θ X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  have hj : (Xᘁ : C) ◁ (TensorCat.leftDualOfRightDualIso X).inv ≫
      ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    rw [← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [TensorCat.toRightCoendLeg, Category.assoc, Category.assoc, reassoc_of% hN,
    whisker_exchange_assoc, he, hj, rightAdjointMate_comp_evaluation]

/-- The little arc closed by the evaluation is the dimension. -/
theorem arcMorphism_comp_evaluation (hθ : TensorCat.IsRibbon θ) (X : C) :
    arcMorphism θ X ≫ ε_ X (Xᘁ : C) = TensorCat.ribbonDim θ X := by
  let _ := TensorCat.twistedPairing θ X
  rw [arcMorphism_eq, TensorCat.ribbonDim, ← hθ.leftTrace_eq_ribbonTrace X (Xᘁ : C)]
  simp [Pivotal.leftTrace]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The value of a little arc at the twist or its inverse and the counit, on a colour with a scalar
twist. -/
theorem arcLeg_twist (hθ : TensorCat.IsRibbon θ) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) {X : C} {s : k}
    (hs : θ.hom.app X = s • 𝟙 X) (hs0 : s ≠ 0) :
    (arcMorphism θ X ≫ TensorCat.toRightCoendLeg i X) ≫ θF.hom ≫ ε =
        s • TensorCat.ribbonDim θ X ∧
      (arcMorphism θ X ≫ TensorCat.toRightCoendLeg i X) ≫ θF.inv ≫ ε =
        s⁻¹ • TensorCat.ribbonDim θ X := by
  have hinv : θ.inv.app X = s⁻¹ • 𝟙 X := by
    rw [← cancel_epi (θ.hom.app X), Iso.hom_inv_id_app]
    simp [hs, smul_smul, inv_mul_cancel₀ hs0]
  have hF' : i (Xᘁ : C) ≫ θF.inv = ((θ.inv.app X)ᘁ) ▷ _ ≫ i (Xᘁ : C) := by
    rw [← cancel_mono θF.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hθF, ← comp_whiskerRight_assoc, ← hθ.2 X, ← comp_rightAdjointMate, Iso.hom_inv_id_app]
    simp
  constructor
  · refine (arcLeg_comp he (X := X) (f := θ.hom.app X) ?_).trans ?_
    · exact (hθF _).trans (by rw [← hθ.2 X])
    rw [hs]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, arcMorphism_comp_evaluation hθ]
  · refine (arcLeg_comp he (X := X) (f := θ.inv.app X) hF').trans ?_
    rw [hinv]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, arcMorphism_comp_evaluation hθ]

end DefectTQFT.RT
