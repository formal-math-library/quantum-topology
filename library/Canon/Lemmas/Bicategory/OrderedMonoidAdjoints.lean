import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.Lemmas.Bicategory.OrderedMonoidDualPair

/-!
# 1-cells with all adjoints in the bicategory of a preorder

In the locally discrete bicategory of a preorder there is one 1-cell `a ⟶ b` when `a ≤ b`, and a
1-cell `a ⟶ b` has all adjoints exactly when `b ≤ a`
(`OrderedMonoidDualPair.hasAllAdjoints_iff`).
-/

namespace OrderedMonoidDualPair

open CategoryTheory Bicategory OrderedMonoidGray

universe u

variable {M : Type u} [Preorder M]

/-- A 1-cell `a ⟶ b` of the bicategory of a preorder has all adjoints exactly when `b ≤ a`. -/
theorem hasAllAdjoints_iff {a b : LocallyDiscrete M} (f : a ⟶ b) :
    HasAllAdjoints f ↔ b.as ≤ a.as := by
  constructor
  · rintro ⟨P, hP, hPf⟩
    obtain ⟨-, r, -, -⟩ := hP f hPf
    exact le_of_cell r
  · intro h
    refine ⟨fun x y _ => y.as ≤ x.as, fun x y g hg => ?_, h⟩
    exact ⟨⟨cell hg, le_of_cell g, ⟨adjunction _ _⟩⟩, ⟨cell hg, le_of_cell g, ⟨adjunction _ _⟩⟩⟩

end OrderedMonoidDualPair
