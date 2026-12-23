/-
An exact pairing from one zigzag in an idempotent complete category.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exact pairings from one zigzag

* `CategoryOfModularObject.exists_exactPairing_of_zigzag`: in an idempotent complete monoidal
  category a copairing and a pairing with one zigzag give an exact pairing, by splitting the
  other zigzag.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace BordismPresentation

namespace CategoryOfModularObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In an idempotent complete category one zigzag makes an object have a right dual. -/
theorem exists_exactPairing_of_zigzag [IsIdempotentComplete C] {b j : C} (c : 𝟙_ C ⟶ b ⊗ j)
    (e : j ⊗ b ⟶ 𝟙_ C) (h : c ▷ b ≫ (α_ b j b).hom ≫ b ◁ e = (λ_ b).hom ≫ (ρ_ b).inv) :
    ∃ j' : C, Nonempty (ExactPairing b j') := by
  let z : j ⟶ j := 𝟙 _ ⊗≫ j ◁ c ⊗≫ e ▷ j ⊗≫ 𝟙 _
  have hz : z ▷ b ≫ e = e := by
    calc z ▷ b ≫ e = 𝟙 _ ⊗≫ j ◁ c ▷ b ⊗≫ (e ▷ (j ⊗ b) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
          simp only [z]; monoidal
      _ = 𝟙 _ ⊗≫ j ◁ c ▷ b ⊗≫ ((j ⊗ b) ◁ e ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ j ◁ (c ▷ b ≫ (α_ b j b).hom ≫ b ◁ e) ⊗≫ e ⊗≫ 𝟙 _ := by monoidal
      _ = e := by rw [h]; monoidal
  have hzz : z ≫ z = z := by
    calc z ≫ z = 𝟙 _ ⊗≫ (z ▷ 𝟙_ C ≫ j ◁ c) ⊗≫ e ▷ j ⊗≫ 𝟙 _ := by
          simp only [z]; monoidal
      _ = 𝟙 _ ⊗≫ j ◁ c ⊗≫ (z ▷ b ≫ e) ▷ j ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = z := by rw [hz]
  obtain ⟨j', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split j z hzz
  refine ⟨j', ⟨{
    coevaluation' := c ≫ b ◁ p
    evaluation' := i ▷ b ≫ e
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · calc j' ◁ (c ≫ b ◁ p) ≫ (α_ j' b j').inv ≫ (i ▷ b ≫ e) ▷ j'
        = 𝟙 _ ⊗≫ j' ◁ c ⊗≫ ((j' ⊗ b) ◁ p ≫ (i ▷ b ≫ e) ▷ j') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (j' ◁ c ≫ i ▷ (b ⊗ j)) ⊗≫ e ▷ j ⊗≫ p ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (i ≫ z ≫ p) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [z]; monoidal
      _ = _ := by
          rw [← hpi, Category.assoc, reassoc_of% hip, hip]; monoidal
  · calc (c ≫ b ◁ p) ▷ b ≫ (α_ b j' b).hom ≫ b ◁ (i ▷ b ≫ e)
        = c ▷ b ≫ (α_ b j b).hom ≫ b ◁ ((p ≫ i) ▷ b ≫ e) := by monoidal
      _ = _ := by rw [hpi, hz, h]

end CategoryOfModularObject

end BordismPresentation
