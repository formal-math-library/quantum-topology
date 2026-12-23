import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Caps, crossings and scalars in a braided monoidal category

Moves of the graphical calculus used to compute closed loops in ribbon categories, stated for a
monoidal or braided monoidal category with no twist.

## Main results

* `CategoryTheory.RibbonCategory.whiskerRight_evaluation_injective`: a morphism into a right dual
  is determined by its pairing.
* `CategoryTheory.RibbonCategory.rightDualIso_hom_whiskerRight_evaluation`: the comparison of two
  right duals carries one evaluation to the other.
* `CategoryTheory.RibbonCategory.braiding_cap_slide`: a strand crossing over both legs of a cap
  slides off it.
* `CategoryTheory.RibbonCategory.doubleBraiding_braiding_tensor_evaluation`: the braided
  evaluation of a tensor product, after the double braiding, is the nest of the two braided
  evaluations.
* `CategoryTheory.RibbonCategory.tensorUnit_end_comm`: endomorphisms of the unit object commute.
* `CategoryTheory.RibbonCategory.whiskerLeft_tensorUnit_end`: an endomorphism of the unit object
  acts in the same way on the two sides of an object.
* `CategoryTheory.RibbonCategory.tensorUnit_loop`: the loop of the unit object, closed along any
  exact pairing, is the identity.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RibbonCategory

/-- A morphism into a right dual `Y'` of `Y` is determined by its pairing with `Y`. -/
theorem whiskerRight_evaluation_injective {W Y Y' : C} [ExactPairing Y Y'] {f g : W ⟶ Y'}
    (h : f ▷ Y ≫ ε_ Y Y' = g ▷ Y ≫ ε_ Y Y') : f = g := by
  have key : ∀ k : W ⟶ Y',
      (tensorRightHomEquiv W Y Y' (𝟙_ C)).symm (k ≫ (λ_ Y').inv) = k ▷ Y ≫ ε_ Y Y' := by
    intro k
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  have h2 := (tensorRightHomEquiv W Y Y' (𝟙_ C)).symm.injective
    (a₁ := f ≫ (λ_ Y').inv) (a₂ := g ≫ (λ_ Y').inv) (by rw [key, key, h])
  simpa using h2

/-- The comparison `W₁ ≅ W₂` of two right duals of `Z` carries the first evaluation to the
second. -/
theorem rightDualIso_hom_whiskerRight_evaluation {Z W₁ W₂ : C} (p₁ : ExactPairing Z W₁)
    (p₂ : ExactPairing Z W₂) :
    (rightDualIso p₁ p₂).hom ▷ Z ≫ @ExactPairing.evaluation C _ _ Z W₂ p₂ =
      @ExactPairing.evaluation C _ _ Z W₁ p₁ := by
  have h := @rightAdjointMate_comp_evaluation C _ _ Z Z ⟨W₂⟩ ⟨W₁⟩ (𝟙 Z)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- A strand crossing over both legs of a cap slides off it: `(ev ⊗ 1) ∘ c_{Z,P⊗Q} = c_{Z,𝟙} ∘
(1 ⊗ ev)`, with `c_{Z,P⊗Q}` written by the hexagon. -/
theorem braiding_cap_slide [BraidedCategory C] (Z P Q : C) (e : P ⊗ Q ⟶ 𝟙_ C) :
    (α_ Z P Q).inv ≫ (β_ Z P).hom ▷ Q ≫ (α_ P Z Q).hom ≫ P ◁ (β_ Z Q).hom ≫ (α_ P Q Z).inv ≫
      e ▷ Z = Z ◁ e ≫ (ρ_ Z).hom ≫ (λ_ Z).inv := by
  have h := BraidedCategory.braiding_naturality_right Z e
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  simpa only [Category.assoc] using h.symm

/-- The braided evaluation of a tensor product after the double braiding is the tensor product of
the braided evaluations: the pairing form of `u_{X⊗Y} ∘ c_{Y,X} c_{X,Y} = u_X ⊗ u_Y` for the
Drinfeld morphisms (Kirillov–Ostrik, §1, p. 13, the tensor clause of (1.5)). -/
theorem doubleBraiding_braiding_tensor_evaluation [BraidedCategory C] (X Y A B : C)
    [ExactPairing X A] [ExactPairing Y B] :
    ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ (B ⊗ A) ≫ (β_ (X ⊗ Y) (B ⊗ A)).hom ≫
        ε_ (X ⊗ Y) (B ⊗ A) =
      𝟙 _ ⊗≫ X ◁ ((β_ Y B).hom ≫ ε_ Y B) ▷ A ⊗≫ ((β_ X A).hom ≫ ε_ X A) := by
  rw [BraidedCategory.braiding_naturality_left_assoc]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫
          B ◁ (X ◁ (β_ Y A).hom ≫ (α_ X A Y).inv ≫ (β_ X A).hom ▷ Y ≫
            (α_ A X Y).hom ≫ A ◁ (β_ X Y).hom) ⊗≫
          B ◁ A ◁ (β_ Y X).hom ⊗≫ B ◁ ε_ X A ▷ Y ⊗≫ ε_ Y B := by
      rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_left_hom, ExactPairing.tensor_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫
          B ◁ ((α_ X Y A).inv ≫ (β_ X Y).hom ▷ A ≫ (α_ Y X A).hom ≫
            Y ◁ (β_ X A).hom ≫ (α_ Y A X).inv ≫ (β_ Y A).hom ▷ X ≫ (α_ A Y X).hom) ⊗≫
          B ◁ A ◁ (β_ Y X).hom ⊗≫ B ◁ ε_ X A ▷ Y ⊗≫ ε_ Y B := by
      rw [BraidedCategory.yang_baxter]
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫ B ◁ (β_ X Y).hom ▷ A ⊗≫
          B ◁ Y ◁ (β_ X A).hom ⊗≫
          B ◁ ((α_ Y A X).inv ≫ (β_ Y A).hom ▷ X ≫ (α_ A Y X).hom ≫ A ◁ (β_ Y X).hom ≫
            (α_ A X Y).inv ≫ ε_ X A ▷ Y) ⊗≫ ε_ Y B := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫ B ◁ (β_ X Y).hom ▷ A ⊗≫
          B ◁ Y ◁ (β_ X A).hom ⊗≫
          B ◁ (Y ◁ ε_ X A ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫ ε_ Y B := by
      rw [braiding_cap_slide]
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫ B ◁ (β_ X Y).hom ▷ A ⊗≫
          ((B ⊗ Y) ◁ ((β_ X A).hom ≫ ε_ X A) ≫ ε_ Y B ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫ (β_ X B).hom ▷ Y ▷ A ⊗≫ B ◁ (β_ X Y).hom ▷ A ⊗≫
          (ε_ Y B ▷ (X ⊗ A) ≫ 𝟙_ C ◁ ((β_ X A).hom ≫ ε_ X A)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫
          ((α_ X B Y).inv ≫ (β_ X B).hom ▷ Y ≫ (α_ B X Y).hom ≫ B ◁ (β_ X Y).hom ≫
            (α_ B Y X).inv ≫ ε_ Y B ▷ X) ▷ A ⊗≫ ((β_ X A).hom ≫ ε_ X A) := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y B).hom ▷ A ⊗≫
          (X ◁ ε_ Y B ≫ (ρ_ X).hom ≫ (λ_ X).inv) ▷ A ⊗≫ ((β_ X A).hom ≫ ε_ X A) := by
      rw [braiding_cap_slide]
    _ = _ := by
      monoidal

/-- Endomorphisms of the unit object commute (the Eckmann–Hilton argument). -/
theorem tensorUnit_end_comm (s t : 𝟙_ C ⟶ 𝟙_ C) : s ≫ t = t ≫ s := by
  calc
    s ≫ t = (λ_ (𝟙_ C)).inv ≫ (s ▷ 𝟙_ C ≫ 𝟙_ C ◁ t) ≫ (λ_ (𝟙_ C)).hom := by monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ t ≫ s ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by rw [whisker_exchange]
    _ = t ≫ s := by monoidal

/-- In a braided monoidal category an endomorphism `s` of the unit object acts in the same way on
the two sides of an object: `X ◁ s` is `s ▷ X` carried along the unitors. -/
theorem whiskerLeft_tensorUnit_end [BraidedCategory C] (X : C) (s : 𝟙_ C ⟶ 𝟙_ C) :
    X ◁ s = (ρ_ X).hom ≫ (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := BraidedCategory.braiding_naturality_left s X
  rw [braiding_tensorUnit_left] at h
  rw [h, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The loop of the unit object, closed along any exact pairing `(𝟙, Y)` and crossed by the
braiding `c_{𝟙,Y} = λ_Y ≫ ρ_Y⁻¹`, is the identity of `𝟙`. -/
theorem tensorUnit_loop (Y : C) [ExactPairing (𝟙_ C) Y] :
    η_ (𝟙_ C) Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ ε_ (𝟙_ C) Y = 𝟙 (𝟙_ C) := by
  have h : η_ (𝟙_ C) Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ ε_ (𝟙_ C) Y =
      (λ_ (𝟙_ C)).inv ≫ (η_ (𝟙_ C) Y ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) Y) ≫
        (λ_ (𝟙_ C)).hom := by
    monoidal
  rw [h, ExactPairing.evaluation_coevaluation]
  monoidal

end RibbonCategory

end CategoryTheory
