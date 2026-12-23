/-
Cancelling a whiskered 1-cell that has an inverse on one side.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Whiskering with a 1-cell that has a one-sided inverse is injective

* `CategoryTheory.Bicategory.eq_of_whiskerRight_eq`, `eq_of_whiskerLeft_eq`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Right whiskering with a 1-cell that has a right inverse up to an invertible 2-cell is
injective on 2-cells. -/
theorem eq_of_whiskerRight_eq {a b c : B} {u : b ⟶ c} {u' : c ⟶ b} (i : u ≫ u' ≅ 𝟙 b)
    {p q : a ⟶ b} {x y : p ⟶ q} (h : x ▷ u = y ▷ u) : x = y := by
  have key : ∀ z : p ⟶ q, z = (ρ_ p).inv ≫ p ◁ i.inv ≫ (α_ p u u').inv ≫ (z ▷ u) ▷ u' ≫
      (α_ q u u').hom ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
    intro z
    calc
      z = (ρ_ p).inv ≫ (z ▷ 𝟙 b ≫ q ◁ i.inv) ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
        simp
      _ = (ρ_ p).inv ≫ (p ◁ i.inv ≫ z ▷ (u ≫ u')) ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
        rw [whisker_exchange]
      _ = _ := by
        bicategory
  rw [key x, key y, h]

/-- Left whiskering with a 1-cell that has a left inverse up to an invertible 2-cell is
injective on 2-cells. -/
theorem eq_of_whiskerLeft_eq {a b c : B} {u : a ⟶ b} {u' : b ⟶ a} (i : u' ≫ u ≅ 𝟙 b)
    {p q : b ⟶ c} {x y : p ⟶ q} (h : u ◁ x = u ◁ y) : x = y := by
  have key : ∀ z : p ⟶ q, z = (λ_ p).inv ≫ i.inv ▷ p ≫ (α_ u' u p).hom ≫ u' ◁ u ◁ z ≫
      (α_ u' u q).inv ≫ i.hom ▷ q ≫ (λ_ q).hom := by
    intro z
    calc
      z = (λ_ p).inv ≫ (𝟙 b ◁ z ≫ i.inv ▷ q) ≫ i.hom ▷ q ≫ (λ_ q).hom := by
        simp
      _ = (λ_ p).inv ≫ (i.inv ▷ p ≫ (u' ≫ u) ◁ z) ≫ i.hom ▷ q ≫ (λ_ q).hom := by
        rw [whisker_exchange]
      _ = _ := by
        bicategory
  rw [key x, key y, h]

end CategoryTheory.Bicategory
