/-
The two zig-zags of a pairing and a copairing in a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Zig-zags in a monoidal category

For morphisms `ε : x ⊗ y ⟶ 𝟙` and `η : 𝟙 ⟶ y ⊗ x` of a monoidal category, with no equation
assumed between them, there are two zig-zags: `zigzagOne ε η : x ⟶ x`, first `η` on the right of
`x` and then `ε`, and `zigzagTwo ε η : y ⟶ y`, first `η` on the left of `y` and then `ε`.

* `whiskerLeft_zigzagTwo_comp`, `comp_zigzagTwo_whiskerRight`: a zig-zag on one strand of `ε` or
  of `η` can be moved to the other strand.
* `cup_comp_loop_whiskerRight`, `zigzagTwo_comp_cup`, `loop_whiskerRight_comp_cap`,
  `cap_comp_zigzagOne`: a loop beside a cup or a cap on three strands is a zig-zag beside the
  cup or the cap on the other two strands.
* `zigzagTwo_braiding`, `zigzagOne_braiding`: in a symmetric monoidal category the zig-zags of
  the pairing and copairing composed with the braiding are the zig-zags of `ε` and `η` of the
  other shape.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {x y : C}

/-- The zig-zag `x ⟶ x ⊗ 𝟙 ⟶ x ⊗ (y ⊗ x) ⟶ (x ⊗ y) ⊗ x ⟶ 𝟙 ⊗ x ⟶ x` of `ε : x ⊗ y ⟶ 𝟙` and
`η : 𝟙 ⟶ y ⊗ x`. -/
def zigzagOne (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) : x ⟶ x :=
  (ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv ≫ ε ▷ x ≫ (λ_ x).hom

/-- The zig-zag `y ⟶ 𝟙 ⊗ y ⟶ (y ⊗ x) ⊗ y ⟶ y ⊗ (x ⊗ y) ⟶ y ⊗ 𝟙 ⟶ y` of `ε : x ⊗ y ⟶ 𝟙` and
`η : 𝟙 ⟶ y ⊗ x`. -/
def zigzagTwo (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) : y ⟶ y :=
  (λ_ y).inv ≫ η ▷ y ≫ (α_ y x y).hom ≫ y ◁ ε ≫ (ρ_ y).hom

/-- Under `ε`, the second zig-zag on the second strand is the first zig-zag on the first
strand. -/
theorem whiskerLeft_zigzagTwo_comp (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    x ◁ zigzagTwo ε η ≫ ε = zigzagOne ε η ▷ y ≫ ε := by
  calc x ◁ zigzagTwo ε η ≫ ε
      = 𝟙 _ ⊗≫ x ◁ η ▷ y ⊗≫ ((x ⊗ y) ◁ ε ≫ ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [zigzagTwo]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ η ▷ y ⊗≫ (ε ▷ (x ⊗ y) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = zigzagOne ε η ▷ y ≫ ε := by
        rw [zigzagOne]; monoidal

/-- After `η`, the second zig-zag on the first strand is the first zig-zag on the second
strand. -/
theorem comp_zigzagTwo_whiskerRight (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    η ≫ zigzagTwo ε η ▷ x = η ≫ y ◁ zigzagOne ε η := by
  calc η ≫ zigzagTwo ε η ▷ x
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (y ⊗ x)) ⊗≫ y ◁ ε ▷ x ⊗≫ 𝟙 _ := by
        rw [zigzagTwo]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (y ⊗ x) ◁ η) ⊗≫ y ◁ ε ▷ x ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = η ≫ y ◁ zigzagOne ε η := by
        rw [zigzagOne]; monoidal

/-- The cup `η` on the last two of three strands, followed by the loop `ε ≫ η'` on the first
two, is the first zig-zag followed by the cup `η'` on the first two strands. -/
theorem cup_comp_loop_whiskerRight (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) (η' : 𝟙_ C ⟶ x ⊗ y) :
    𝟙 x ≫ (ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv ≫ (ε ≫ η') ▷ x =
      zigzagOne ε η ≫ (λ_ x).inv ≫ η' ▷ x ≫ (α_ x y x).hom ≫ x ◁ 𝟙 (y ⊗ x) ≫ (α_ x y x).inv := by
  simp only [zigzagOne, Category.assoc, Category.id_comp, comp_whiskerRight, whiskerLeft_id,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The second zig-zag of `e` and `η'`, followed by the cup `η` on the last two of three
strands, is the cup `η'` on the first two strands followed by the loop `e ≫ η` on the last
two. -/
theorem zigzagTwo_comp_cup (e : y ⊗ x ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) (η' : 𝟙_ C ⟶ x ⊗ y) :
    zigzagTwo e η' ≫ (ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv ≫ 𝟙 (x ⊗ y) ▷ x =
      𝟙 x ≫ (λ_ x).inv ≫ η' ▷ x ≫ (α_ x y x).hom ≫ x ◁ (e ≫ η) ≫ (α_ x y x).inv := by
  simp only [zigzagTwo, Category.assoc, Category.id_comp, whiskerLeft_comp, id_whiskerRight,
    Iso.hom_inv_id_assoc, Category.comp_id]

/-- The loop `ε ≫ η'` on the first two of three strands, followed by the cap `ε'` on the last
two, is the cap `ε` on the first two strands followed by the second zig-zag of `ε'` and `η'`. -/
theorem loop_whiskerRight_comp_cap (ε : x ⊗ y ⟶ 𝟙_ C) (ε' : y ⊗ x ⟶ 𝟙_ C)
    (η' : 𝟙_ C ⟶ x ⊗ y) :
    (ε ≫ η') ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε' ≫ (ρ_ x).hom ≫ 𝟙 x =
      (α_ x y x).hom ≫ x ◁ 𝟙 (y ⊗ x) ≫ (α_ x y x).inv ≫ ε ▷ x ≫ (λ_ x).hom ≫
        zigzagTwo ε' η' := by
  simp only [zigzagTwo, Category.assoc, Category.id_comp, comp_whiskerRight, whiskerLeft_id,
    Iso.hom_inv_id_assoc, Category.comp_id]

/-- The cap `ε'` on the last two of three strands, followed by the first zig-zag of `ε` and
`η`, is the loop `ε' ≫ η` on the last two strands followed by the cap `ε` on the first two. -/
theorem cap_comp_zigzagOne (ε : x ⊗ y ⟶ 𝟙_ C) (ε' : y ⊗ x ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    𝟙 (x ⊗ y) ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε' ≫ (ρ_ x).hom ≫ zigzagOne ε η =
      (α_ x y x).hom ≫ x ◁ (ε' ≫ η) ≫ (α_ x y x).inv ≫ ε ▷ x ≫ (λ_ x).hom ≫ 𝟙 x := by
  simp only [zigzagOne, Category.assoc, Category.id_comp, whiskerLeft_comp, id_whiskerRight,
    Iso.hom_inv_id_assoc, Category.comp_id]

section Symmetric

variable [SymmetricCategory C]

/-- Moving `x₁` and then `y` to the right of `x₂` is moving `x₁ ⊗ y` to the right of `x₂`. -/
theorem braiding_comp_braiding_tensor (x₁ y x₂ : C) :
    (β_ x₁ (y ⊗ x₂)).hom ≫ (α_ y x₂ x₁).hom ≫ (β_ y (x₂ ⊗ x₁)).hom ≫ (α_ x₂ x₁ y).hom =
      (α_ x₁ y x₂).inv ≫ (β_ (x₁ ⊗ y) x₂).hom := by
  rw [braiding_tensor_right_hom, braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Category.comp_id]
  rw [yang_baxter_assoc, ← whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id,
    Category.comp_id]

/-- The second zig-zag of `ε` and `η` composed with the braiding is the first zig-zag of `ε`
and `η`. -/
theorem zigzagTwo_braiding (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    zigzagTwo ((β_ y x).hom ≫ ε) (η ≫ (β_ y x).hom) = zigzagOne ε η := by
  have h₁ : (λ_ x).inv ≫ η ▷ x = (ρ_ x).inv ≫ x ◁ η ≫ (β_ x (y ⊗ x)).hom := by
    rw [braiding_naturality_right, braiding_tensorUnit_right]
    simp
  have h₂ : (β_ (x ⊗ y) x).hom ≫ x ◁ ε ≫ (ρ_ x).hom = ε ▷ x ≫ (λ_ x).hom := by
    rw [← braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp
  calc zigzagTwo ((β_ y x).hom ≫ ε) (η ≫ (β_ y x).hom)
      = ((λ_ x).inv ≫ η ▷ x) ≫ ((β_ y x).hom ▷ x ≫ (α_ x y x).hom ≫ x ◁ (β_ y x).hom) ≫
          x ◁ ε ≫ (ρ_ x).hom := by
        simp only [zigzagTwo, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = ((ρ_ x).inv ≫ x ◁ η ≫ (β_ x (y ⊗ x)).hom) ≫
          ((α_ y x x).hom ≫ (β_ y (x ⊗ x)).hom ≫ (α_ x x y).hom) ≫ x ◁ ε ≫ (ρ_ x).hom := by
        rw [h₁, hexagon_forward]
    _ = (ρ_ x).inv ≫ x ◁ η ≫ ((β_ x (y ⊗ x)).hom ≫ (α_ y x x).hom ≫ (β_ y (x ⊗ x)).hom ≫
          (α_ x x y).hom) ≫ x ◁ ε ≫ (ρ_ x).hom := by
        simp only [Category.assoc]
    _ = (ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv ≫ (β_ (x ⊗ y) x).hom ≫ x ◁ ε ≫ (ρ_ x).hom := by
        rw [braiding_comp_braiding_tensor]
        simp only [Category.assoc]
    _ = zigzagOne ε η := by
        rw [h₂, zigzagOne]

/-- The first zig-zag of `ε` and `η` composed with the braiding is the second zig-zag of `ε`
and `η`. -/
theorem zigzagOne_braiding (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    zigzagOne ((β_ y x).hom ≫ ε) (η ≫ (β_ y x).hom) = zigzagTwo ε η := by
  have h := zigzagTwo_braiding ((β_ y x).hom ≫ ε) (η ≫ (β_ y x).hom)
  simp only [Category.assoc, SymmetricCategory.symmetry, SymmetricCategory.symmetry_assoc,
    Category.comp_id] at h
  exact h.symm

end Symmetric

end CategoryTheory.MonoidalCategory
