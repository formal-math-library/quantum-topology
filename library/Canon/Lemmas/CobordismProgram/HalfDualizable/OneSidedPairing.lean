import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# A coevaluation with an evaluation on each side

Two evaluations, each satisfying one zigzag identity with the same coevaluation, are equal, so
they make an exact pairing with it.

## Main results

* `CategoryTheory.nonempty_exactPairing_iff_one_sided`
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- An exact pairing is a coevaluation with an evaluation for each zigzag identity. -/
theorem nonempty_exactPairing_iff_one_sided :
    Nonempty (ExactPairing X Y) ↔ ∃ (η : 𝟙_ C ⟶ X ⊗ Y) (ε ε' : Y ⊗ X ⟶ 𝟙_ C),
      η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv ∧
        Y ◁ η ≫ (α_ Y X Y).inv ≫ ε' ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  refine ⟨fun ⟨p⟩ => ⟨_, _, _, p.evaluation_coevaluation', p.coevaluation_evaluation'⟩, ?_⟩
  rintro ⟨η, ε, ε', h, h'⟩
  obtain rfl : ε' = ε := calc
    ε' = 𝟙 _ ⊗≫ Y ◁ (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε) ⊗≫ ε' ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ ((Y ⊗ X) ◁ ε ≫ ε' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ (ε' ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y ◁ η ≫ (α_ Y X Y).inv ≫ ε' ▷ Y) ▷ X ⊗≫ ε ⊗≫ 𝟙 _ := by monoidal
    _ = ε := by rw [h']; monoidal
  exact ⟨{ coevaluation' := η, evaluation' := ε',
           coevaluation_evaluation' := h', evaluation_coevaluation' := h }⟩

end CategoryTheory
