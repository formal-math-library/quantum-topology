import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Endomorphisms which slide around an evaluation slide around the coevaluation
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Mates with respect to the evaluation are mates with respect to the coevaluation. -/
theorem coevaluation_turn {A B : C} [ExactPairing A B] (f : A ⟶ A) (g : B ⟶ B)
    (h : g ▷ A ≫ ε_ A B = B ◁ f ≫ ε_ A B) :
    η_ A B ≫ f ▷ B = η_ A B ≫ A ◁ g := by
  symm
  calc η_ A B ≫ A ◁ g
    _ = η_ A B ≫ A ◁ (g ≫ (ρ_ B).inv ≫ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ≫ (λ_ B).hom) := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = η_ A B ⊗≫ A ◁ (g ▷ 𝟙_ C ≫ B ◁ η_ A B) ⊗≫ A ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = η_ A B ⊗≫ A ◁ (B ◁ η_ A B) ⊗≫ A ◁ ((g ▷ A ≫ ε_ A B) ▷ B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = η_ A B ⊗≫ A ◁ (B ◁ η_ A B) ⊗≫ A ◁ ((B ◁ f ≫ ε_ A B) ▷ B) ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ (η_ A B ▷ 𝟙_ C ≫ (A ⊗ B) ◁ (η_ A B ≫ f ▷ B)) ⊗≫ A ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ A B ≫ f ▷ B) ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = η_ A B ≫ f ▷ B := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end CategoryTheory.ExactPairing
