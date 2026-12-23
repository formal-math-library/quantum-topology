/-
A loop made by a hole braids with a tube that slides through it.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Braiding from sliding

For an endomorphism `T` of an object with cells `η : 𝟙 ⟶ T` and `ε : T ⟶ 𝟙`, a cell `J` of
`T ≫ T` gives the loop `B = η ▷ T ≫ J ≫ T ◁ ε` of `T`.  If opening a hole in the middle of
`J, x, J` and closing it leaves `x, J, x`, then `B` and `x` satisfy the braid relation.  This is
the step of Theorem 49 of Bartlett, Douglas, Schommer-Pries and Vicary that uses no more than
interchange.

## Main results

* `BordismPresentation.MappingClass.braid_of_slide`.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.MappingClass

variable {B : Type u} [Bicategory.{w, v} B] {A : B} {T : A ⟶ A}

/-- The loop of `T` made by a hole and a cell of `T ≫ T`. -/
def holeLoop (η : 𝟙 A ⟶ T) (ε : T ⟶ 𝟙 A) (J : T ≫ T ⟶ T ≫ T) : T ⟶ T :=
  (λ_ T).inv ≫ η ▷ T ≫ J ≫ T ◁ ε ≫ (ρ_ T).hom

/-- **A tube which slides through a hole braids with the loop of the hole.** -/
theorem braid_of_slide (η : 𝟙 A ⟶ T) (ε : T ⟶ 𝟙 A) (J : T ≫ T ⟶ T ≫ T) (x : T ⟶ T)
    (h : T ◁ ((λ_ T).inv ≫ η ▷ T) ≫ T ◁ J ≫ T ◁ x ▷ T ≫
        ((α_ T T T).inv ≫ J ▷ T ≫ (α_ T T T).hom) ≫ T ◁ (ε ▷ T ≫ (λ_ T).hom) =
      T ◁ x ≫ J ≫ x ▷ T) :
    holeLoop η ε J ≫ x ≫ holeLoop η ε J = x ≫ holeLoop η ε J ≫ x := by
  calc holeLoop η ε J ≫ x ≫ holeLoop η ε J
      = 𝟙 T ⊗≫ η ▷ T ⊗≫ J ⊗≫ (T ◁ ε ≫ x ▷ 𝟙 A) ⊗≫ η ▷ T ⊗≫ J ⊗≫ T ◁ ε ⊗≫ 𝟙 T := by
        simp only [holeLoop]; bicategory
    _ = 𝟙 T ⊗≫ η ▷ T ⊗≫ (J ≫ x ▷ T) ⊗≫ (𝟙 A ◁ (T ◁ ε) ≫ η ▷ (T ≫ 𝟙 A)) ⊗≫
          J ⊗≫ T ◁ ε ⊗≫ 𝟙 T := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 T ⊗≫ η ▷ T ⊗≫ (𝟙 A ◁ (J ≫ x ▷ T) ≫ η ▷ (T ≫ T)) ⊗≫ ((T ≫ T) ◁ ε ≫ J ▷ 𝟙 A) ⊗≫
          T ◁ ε ⊗≫ 𝟙 T := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 T ⊗≫ η ▷ T ⊗≫ η ▷ (T ≫ T) ⊗≫ T ◁ (J ≫ x ▷ T) ⊗≫ J ▷ T ⊗≫
          (T ◁ (T ◁ ε ≫ ε ▷ 𝟙 A)) ⊗≫ 𝟙 T := by
        rw [whisker_exchange η (J ≫ x ▷ T), whisker_exchange J ε]; bicategory
    _ = 𝟙 T ⊗≫ ((η ▷ 𝟙 A ≫ T ◁ η)) ▷ T ⊗≫ T ◁ (J ≫ x ▷ T) ⊗≫ J ▷ T ⊗≫
          T ◁ (ε ▷ T ⊗≫ ε) ⊗≫ 𝟙 T := by
        rw [← whisker_exchange η η, whisker_exchange ε ε]; bicategory
    _ = 𝟙 T ⊗≫ η ▷ T ⊗≫ (T ◁ ((λ_ T).inv ≫ η ▷ T) ≫ T ◁ J ≫ T ◁ x ▷ T ≫
          ((α_ T T T).inv ≫ J ▷ T ≫ (α_ T T T).hom) ≫ T ◁ (ε ▷ T ≫ (λ_ T).hom)) ⊗≫
            T ◁ ε ⊗≫ 𝟙 T := by
        bicategory
    _ = 𝟙 T ⊗≫ (η ▷ T ≫ T ◁ x) ⊗≫ J ⊗≫ (x ▷ T ≫ T ◁ ε) ⊗≫ 𝟙 T := by
        rw [h]; bicategory
    _ = x ≫ holeLoop η ε J ≫ x := by
        rw [← whisker_exchange η x, ← whisker_exchange x ε]
        simp only [holeLoop]
        bicategory

end BordismPresentation.MappingClass
