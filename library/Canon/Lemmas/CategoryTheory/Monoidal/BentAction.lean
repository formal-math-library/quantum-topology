import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Canon.Lemmas.CategoryTheory.Monoidal.ActionAlgebra

/-!
# Bent actions in braided categories

Moving the second factor of a bent action to the left of a bundle, and commuting a bent action
with the crossing and curl of its transpose.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BentAction

open ActionAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [ExactPairing X X]

omit [BraidedCategory C] in
theorem bendAt_comp_bend {L M : C} (F : L ⊗ X ⟶ M ⊗ X) (a : (X ⊗ X) ⊗ X ⟶ X) :
    LoopTurn.bendAt F ≫ M ◁ LoopTurn.bend a =
      LoopTurn.bendAt (LoopTurn.bendAt F ▷ X ≫ (α_ M (X ⊗ X) X).hom ≫ M ◁ a) :=
  calc _ = 𝟙 _ ⊗≫ (LoopTurn.bendAt F ▷ 𝟙_ C ≫ (M ⊗ (X ⊗ X)) ◁ η_ X X) ⊗≫
        (M ◁ a) ▷ X ⊗≫ 𝟙 _ := by
        simp only [LoopTurn.bend]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ η_ X X ⊗≫
        (LoopTurn.bendAt F ▷ X ≫ (α_ M (X ⊗ X) X).hom ≫ M ◁ a) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        simp only [LoopTurn.bendAt]
        monoidal

omit [BraidedCategory C] in
/-- An endomorphism sliding around the minimum moves from the bent end to the input. -/
theorem bend_comp_whiskerLeft {L : C} (F : L ⊗ X ⟶ X) (K : X ⟶ X)
    (hK : η_ X X ≫ K ▷ X = η_ X X ≫ X ◁ K) :
    LoopTurn.bend F ≫ X ◁ K = LoopTurn.bend (L ◁ K ≫ F) := by
  simp only [LoopTurn.bend]
  calc _ = 𝟙 _ ⊗≫ L ◁ η_ X X ⊗≫ (F ▷ X ≫ X ◁ K) := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (η_ X X ≫ X ◁ K) ⊗≫ F ▷ X := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [← hK]
        monoidal

/-- The pair born beside a bundle, moved to its left, is born at the far left and passes one
strand. -/
theorem actionBirth_braiding_inv {P A : C} (a₁ : P ⊗ (A ⊗ X) ⟶ A ⊗ X)
    (a₂ : P ⊗ (X ⊗ A) ⟶ X ⊗ A) (h : P ◁ (β_ X A).hom ≫ a₁ = a₂ ≫ (β_ X A).hom) :
    (P ◁ ((ρ_ A).inv ≫ A ◁ η_ X X ≫ (α_ A X X).inv) ≫
        (α_ P (A ⊗ X) X).inv ≫ a₁ ▷ X ≫ (α_ A X X).hom) ≫ (β_ (X ⊗ X) A).inv =
      ((ρ_ P).inv ≫ P ◁ η_ X X ≫ (α_ P X X).inv ≫ (β_ X (P ⊗ X)).inv ≫
          (α_ X P X).inv) ▷ A ≫
        ((α_ (X ⊗ P) X A).hom ≫ ((α_ X P (X ⊗ A)).hom ≫ X ◁ a₂) ≫ (α_ X X A).inv) ≫
          (β_ X X).hom ▷ A := by
  have ha : (ρ_ A).inv ≫ A ◁ η_ X X =
      (λ_ A).inv ≫ η_ X X ▷ A ≫ (β_ (X ⊗ X) A).hom := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
    simp
  have hc : (β_ X A).hom ▷ X ≫ (α_ A X X).hom ≫ (β_ (X ⊗ X) A).inv =
      (α_ X A X).hom ≫ X ◁ (β_ X A).inv ≫ (α_ X X A).inv := by
    rw [BraidedCategory.braiding_tensor_left_inv]
    simp
  have hd := braiding_conj (Y := X) ((α_ P X A).hom ≫ a₂)
  calc _ = 𝟙 _ ⊗≫ P ◁ ((ρ_ A).inv ≫ A ◁ η_ X X) ⊗≫
        a₁ ▷ X ⊗≫ (β_ (X ⊗ X) A).inv := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ X X ▷ A ⊗≫ P ◁ X ◁ (β_ X A).hom ⊗≫
        (P ◁ (β_ X A).hom ≫ a₁) ▷ X ⊗≫ (β_ (X ⊗ X) A).inv := by
        rw [ha, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ X X ▷ A ⊗≫ P ◁ X ◁ (β_ X A).hom ⊗≫ a₂ ▷ X ⊗≫
          ((β_ X A).hom ▷ X ≫ (α_ A X X).hom ≫ (β_ (X ⊗ X) A).inv) := by
        rw [h]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ X X ▷ A ⊗≫
        ((P ⊗ X) ◁ (β_ X A).hom ≫ (α_ (P ⊗ X) A X).inv ≫
          ((α_ P X A).hom ≫ a₂) ▷ X ≫ (α_ X A X).hom ≫ X ◁ (β_ X A).inv) ⊗≫ 𝟙 _ := by
        rw [hc]
        monoidal
    _ = _ := by
        rw [hd]
        monoidal

/-- The bent action commutes with the crossing and curl giving its transpose. -/
theorem bend_comp_crossingCurl (a : (X ⊗ X) ⊗ X ⟶ X) (K : X ⟶ X)
    (hη : η_ X X ≫ (β_ X X).hom ≫ K ▷ X = η_ X X)
    (ht : a ▷ X ≫ ε_ X X = (β_ (X ⊗ X) X).hom ▷ X ≫ (α_ X (X ⊗ X) X).hom ≫
      X ◁ (((β_ X X).hom ≫ K ▷ X) ▷ X ≫ a) ≫ ε_ X X) :
    LoopTurn.bend a ≫ (β_ X X).hom ≫ K ▷ X =
      ((β_ X X).hom ≫ K ▷ X) ≫ LoopTurn.bend a := by
  have hr : ((β_ X X).hom ≫ K ▷ X) ≫ LoopTurn.bend a =
      (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ η_ X X ≫ actRight X a := by
    rw [coevaluation_transpose a _ ht]
    simp only [LoopTurn.bend, actLeft]
    calc _ = 𝟙 _ ⊗≫ (((β_ X X).hom ≫ K ▷ X) ▷ 𝟙_ C ≫ (X ⊗ X) ◁ η_ X X) ⊗≫ a ▷ X := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  rw [hr]
  have hk : (X ⊗ X) ◁ K ≫ (β_ (X ⊗ X) X).hom = (β_ (X ⊗ X) X).hom ≫ K ▷ (X ⊗ X) :=
    BraidedCategory.braiding_naturality_right _ _
  simp only [LoopTurn.bend, actRight, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (η_ X X ≫ (β_ X X).hom) ⊗≫
        (β_ (X ⊗ X) X).hom ▷ X ⊗≫ (X ◁ a ≫ K ▷ X) := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (η_ X X ≫ (β_ X X).hom) ⊗≫
        ((β_ (X ⊗ X) X).hom ≫ K ▷ (X ⊗ X)) ▷ X ⊗≫ X ◁ a := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (η_ X X ≫ (β_ X X).hom ≫ K ▷ X) ⊗≫
        (β_ (X ⊗ X) X).hom ▷ X ⊗≫ X ◁ a := by
        rw [← hk]
        monoidal
    _ = _ := by
        rw [hη]
        monoidal

end CategoryTheory.BentAction
