/-
The contraction with an action on one of two factors.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The contraction with an action on one of two factors

When the acting object is itself one factor of a product, the contraction is that of the factor,
whiskered by the other.

## Main results

* `DefectTQFT.contraction_actFirstLeft`, `DefectTQFT.contraction_actSecondRight`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C} [FrobeniusObj A]

/-- The contraction with an action on the second of two factors. -/
theorem contraction_actSecondRight (r : M ⊗ A ⟶ M) (X : C) (l : A ⊗ N ⟶ N) :
    contraction (actSecondRight r X) l =
      (α_ X M N).hom ≫ X ◁ contraction r l ≫ (α_ X M N).inv := by
  simp only [contraction, actSecondRight, MonoidalCategory.tensorHom_def]
  monoidal

/-- The contraction with an action on the first of two factors. -/
theorem contraction_actFirstLeft (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) (X : C) :
    contraction r (actFirstLeft l X) =
      (α_ M N X).inv ≫ contraction r l ▷ X ≫ (α_ M N X).hom := by
  simp only [contraction, actFirstLeft, MonoidalCategory.tensorHom_def]
  monoidal

end DefectTQFT
