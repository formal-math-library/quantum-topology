/-
Interchange of two products when two of four factors are units.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Interchange with units

Let four objects of a braided category stand in two rows and two columns, and let products of the
rows and of the columns be compatible with the interchange of the inner two objects. If the objects
at two opposite corners come from the unit, the products of the other two along the rows and along
the columns agree, or differ by the braiding.

## Main results

* `AdditionalLemmas.CircleCore.product_eq_of_interchange`,
  `AdditionalLemmas.CircleCore.tensorHom_comp_eq_of_interchange`: the products agree.
* `AdditionalLemmas.CircleCore.product_eq_braiding_comp`,
  `AdditionalLemmas.CircleCore.tensorHom_comp_eq_braiding_comp`: they differ by the braiding.
-/

open CategoryTheory MonoidalCategory

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]

/-- To exchange the inner two of four objects, the outer ones being units, is the braiding. -/
theorem tensorμ_outer (X Y : B) : ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫ tensorμ (𝟙_ B) X Y (𝟙_ B) =
    (β_ X Y).hom ≫ ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) := by
  rw [tensorμ]
  monoidal

/-- To exchange two units changes nothing. -/
theorem tensorμ_inner (X Y : B) : ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ B) (𝟙_ B) Y =
    ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) := by
  rw [tensorμ, braiding_tensorUnit_left]
  monoidal

variable {X₁ Y₁ Z₁ X₀ Y₀ Z₀ X Y Z : B} {p₁ : X₁ ⊗ Y₁ ⟶ Z₁} {p₀ : X₀ ⊗ Y₀ ⟶ Z₀} {p : X ⊗ Y ⟶ Z}
  {q₁ : X₁ ⊗ X₀ ⟶ X} {q₀ : Y₁ ⊗ Y₀ ⟶ Y} {q : Z₁ ⊗ Z₀ ⟶ Z}
  (h : tensorμ X₁ Y₁ X₀ Y₀ ≫ (q₁ ⊗ₘ q₀) ≫ p = (p₁ ⊗ₘ p₀) ≫ q)

include h

/-- The products along the rows and along the columns agree. -/
theorem product_eq_of_interchange (u : 𝟙_ B ⟶ Y₁) (v : 𝟙_ B ⟶ X₀) :
    (((ρ_ X₁).inv ≫ X₁ ◁ u ≫ p₁) ⊗ₘ ((λ_ Y₀).inv ≫ v ▷ Y₀ ≫ p₀)) ≫ q =
      (((ρ_ X₁).inv ≫ X₁ ◁ v ≫ q₁) ⊗ₘ ((λ_ Y₀).inv ≫ u ▷ Y₀ ≫ q₀)) ≫ p := by
  have h₁ := tensorμ_natural (𝟙 X₁) u v (𝟙 Y₀)
  rw [id_tensorHom, tensorHom_id, id_tensorHom, tensorHom_id] at h₁
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, ← h,
    reassoc_of% h₁, reassoc_of% tensorμ_inner, ← tensorHom_comp_tensorHom, ←
      tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc]

/-- The products along the rows and along the columns differ by the braiding. -/
theorem product_eq_braiding_comp (u : 𝟙_ B ⟶ X₁) (v : 𝟙_ B ⟶ Y₀) :
    (((λ_ Y₁).inv ≫ u ▷ Y₁ ≫ p₁) ⊗ₘ ((ρ_ X₀).inv ≫ X₀ ◁ v ≫ p₀)) ≫ q =
      (β_ Y₁ X₀).hom ≫
        (((λ_ X₀).inv ≫ u ▷ X₀ ≫ q₁) ⊗ₘ ((ρ_ Y₁).inv ≫ Y₁ ◁ v ≫ q₀)) ≫ p := by
  have h₁ := tensorμ_natural u (𝟙 Y₁) (𝟙 X₀) v
  rw [id_tensorHom, tensorHom_id, id_tensorHom, tensorHom_id] at h₁
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, ← h,
    reassoc_of% h₁, reassoc_of% tensorμ_outer, ← tensorHom_comp_tensorHom, ←
      tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc]

variable {A C : B} {k₁ : A ⟶ Z₁} {k₀ : C ⟶ Z₀}

/-- The products of `A` and `C` along the rows and along the columns agree, if `A` stands in the
first row and column and `C` in the last ones. -/
theorem tensorHom_comp_eq_of_interchange {i : A ⟶ X₁} {j : C ⟶ Y₀} {l₁ : A ⟶ X} {l₀ : C ⟶ Y}
    {u : 𝟙_ B ⟶ Y₁} {v : 𝟙_ B ⟶ X₀} (h₁ : i ≫ (ρ_ X₁).inv ≫ X₁ ◁ u ≫ p₁ = k₁)
    (h₀ : j ≫ (λ_ Y₀).inv ≫ v ▷ Y₀ ≫ p₀ = k₀) (h₁' : i ≫ (ρ_ X₁).inv ≫ X₁ ◁ v ≫ q₁ = l₁)
    (h₀' : j ≫ (λ_ Y₀).inv ≫ u ▷ Y₀ ≫ q₀ = l₀) : (k₁ ⊗ₘ k₀) ≫ q = (l₁ ⊗ₘ l₀) ≫ p := by
  rw [← h₁, ← h₀, ← h₁', ← h₀', ← tensorHom_comp_tensorHom, Category.assoc,
    product_eq_of_interchange h u v, ← Category.assoc, tensorHom_comp_tensorHom]

/-- The products of `A` and `C` along the rows and along the columns differ by the braiding, if `A`
stands in the first row and the last column and `C` in the last row and the first column. -/
theorem tensorHom_comp_eq_braiding_comp {i : A ⟶ Y₁} {j : C ⟶ X₀} {l₁ : A ⟶ Y} {l₀ : C ⟶ X}
    {u : 𝟙_ B ⟶ X₁} {v : 𝟙_ B ⟶ Y₀} (h₁ : i ≫ (λ_ Y₁).inv ≫ u ▷ Y₁ ≫ p₁ = k₁)
    (h₀ : j ≫ (ρ_ X₀).inv ≫ X₀ ◁ v ≫ p₀ = k₀) (h₁' : i ≫ (ρ_ Y₁).inv ≫ Y₁ ◁ v ≫ q₀ = l₁)
    (h₀' : j ≫ (λ_ X₀).inv ≫ u ▷ X₀ ≫ q₁ = l₀) :
    (k₁ ⊗ₘ k₀) ≫ q = (β_ A C).hom ≫ (l₀ ⊗ₘ l₁) ≫ p := by
  rw [← h₁, ← h₀, ← h₁', ← h₀', ← tensorHom_comp_tensorHom, Category.assoc,
    product_eq_braiding_comp h u v, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom_assoc]

end AdditionalLemmas.CircleCore
