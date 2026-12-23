/-
Conjugate cells against the counits.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Conjugate cells against the counits

## Main results

* `BordismPresentation.Planar.conjugateEquiv_counit`: a conjugate pasted with the counit of its
  source adjunction is the cell pasted with the other counit.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B]

/-- Conjugate cells agree against the counits. -/
theorem conjugateEquiv_counit {c e : B} {l₁ l₂ : c ⟶ e} {r₁ r₂ : e ⟶ c}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) (α : l₂ ⟶ l₁) :
    conjugateEquiv adj₁ adj₂ α ▷ l₂ ≫ adj₂.counit = r₁ ◁ α ≫ adj₁.counit := by
  rw [conjugateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l₂ ⊗≫ ((r₁ ◁ α ⊗≫ adj₁.counit) ▷ (r₂ ≫ l₂) ≫
        𝟙 e ◁ adj₂.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [adj₂.left_triangle]; bicategory

end BordismPresentation.Planar
