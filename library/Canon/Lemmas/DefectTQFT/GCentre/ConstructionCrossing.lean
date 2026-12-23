/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding

/-!
# The crossings of a construction of the `G`-centre

The inverses of the enhanced braidings of a construction of the `G`-centre are crossings.

## Main definitions

* `DefectTQFT.IsGCentreConstruction.crossing`
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace DefectTQFT.IsGCentreConstruction

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [IsSpherical C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)

omit [IsSpherical C] in
theorem inverseBraiding_comp_eqToHom {g g' : G} (h : g' = g) {X : C} (hX : γ.component g X)
    (hX' : γ.component g' X) (A : γ.GCentre) :
    (hS.inverseBraiding hX' A).hom ≫
      (eqToHom (congrArg (fun m => (S.action.F m).obj A) h) : _ ⟶ (S.action.F g).obj A).f ▷ X =
        (hS.inverseBraiding hX A).hom := by
  subst h
  have h : (eqToHom rfl : (S.action.F g').obj A ⟶ _).f = 𝟙 _ := rfl
  rw [h, id_whiskerRight, Category.comp_id]

/-- **The crossings of a construction of the `G`-centre.** -/
def crossing (hγ : γ.IsGFusion k) (g : G) (A : γ.GCentre) : Grading.Crossing γ g A where
  pt := (S.action.F g).obj A
  e W hW := hS.inverseBraiding hW A
  natural hW hW' f := hS.inverseBraiding_naturality_left hW hW' f A
  tensor_right W Y hW hY h := by
    have key : ∀ {A A₁ B B₁ P : C} (b : (W ⊗ Y) ⊗ A ⟶ P ⊗ W ⊗ Y) (y : Y ⊗ A ⟶ A₁ ⊗ Y)
        (u : A₁ ⟶ A) (w₁ : W ⊗ A₁ ⟶ B₁ ⊗ W) (w : W ⊗ A ⟶ B ⊗ W) (c : P ⟶ B₁) (d : B₁ ⟶ B)
        (_ : (α_ W Y A).inv ≫ b ≫ c ▷ (W ⊗ Y) ≫ (α_ B₁ W Y).inv =
          W ◁ y ≫ (α_ W A₁ Y).inv ≫ w₁ ▷ Y) (_ : W ◁ u ≫ w = w₁ ≫ d ▷ W),
        b ≫ (c ≫ d) ▷ (W ⊗ Y) = (α_ W Y A).hom ≫ W ◁ (y ≫ u ▷ Y) ≫ (α_ W A Y).inv ≫ w ▷ Y ≫
          (α_ B W Y).hom := by
      intro A A₁ B B₁ P b y u w₁ w c d h₃ h₂
      have h₄ := congrArg (· ▷ Y) h₂
      simp only [comp_whiskerRight] at h₄
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_middle_assoc, reassoc_of% h₄, ← reassoc_of% h₃]
      simp
    have e : (S.action.γ g 1).inv.app A ≫ (S.action.F g).map (S.action.unitIso.hom.app A) =
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (mul_one g)) := by
      rw [← cancel_epi ((S.action.γ g 1).hom.app A), Iso.hom_inv_id_app_assoc, S.action.γ_app_one]
      simp
    rw [← hS.inverseBraiding_comp_eqToHom (mul_one g) h (γ.tensor_mem hW hY) A, ← e,
      ← (hS.inverseBraiding_properties hγ).1 Y hY A]
    exact key _ _ _ _ _ _ _ ((hS.inverseBraiding_properties hγ).2.2 g 1 W Y hW hY A)
      (hS.inverseBraiding_naturality_right hW (S.action.unitIso.hom.app A))
  tensor_left X W hX hW h := by
    have key : ∀ {A B B₁ P : C} (b : (X ⊗ W) ⊗ A ⟶ P ⊗ X ⊗ W) (w : W ⊗ A ⟶ B ⊗ W)
        (x : X ⊗ B ⟶ B₁ ⊗ X) (c : P ⟶ B₁) (d : B₁ ⟶ B)
        (_ : (α_ X W A).inv ≫ b ≫ c ▷ (X ⊗ W) ≫ (α_ B₁ X W).inv =
          X ◁ w ≫ (α_ X B W).inv ≫ x ▷ W),
        b ≫ (c ≫ d) ▷ (X ⊗ W) = (α_ X W A).hom ≫ X ◁ w ≫ (α_ X B W).inv ≫ (x ≫ d ▷ X) ▷ W ≫
          (α_ B X W).hom := by
      intro A B B₁ P b w x c d h₃
      rw [comp_whiskerRight x, Category.assoc, ← reassoc_of% h₃]
      simp
    have e : (S.action.γ 1 g).inv.app A ≫ S.action.unitIso.hom.app ((S.action.F g).obj A) =
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (one_mul g)) := by
      rw [S.action.unitIso_hom_app_F, Iso.inv_hom_id_app_assoc]
    rw [← hS.inverseBraiding_comp_eqToHom (one_mul g) h (γ.tensor_mem hX hW) A, ← e,
      ← (hS.inverseBraiding_properties hγ).1 X hX ((S.action.F g).obj A)]
    exact key _ _ _ _ _ ((hS.inverseBraiding_properties hγ).2.2 1 g X W hX hW A)

end DefectTQFT.IsGCentreConstruction

end
