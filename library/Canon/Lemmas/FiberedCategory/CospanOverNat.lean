import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.Category.Preorder

/-!
# A category over `ℕ` with an arrow that is cartesian only in the weak sense

The cospan `0 ⟶ 2 ⟵ 1` of the ordered set `ℕ` makes the category with three objects `left`,
`right`, `one` and the two arrows `left ⟶ one ⟵ right` a category over `ℕ`.  Its arrow
`right ⟶ one` is cartesian in the weak sense (for the arrows over the same arrow `1 ⟶ 2`), but
the arrow `left ⟶ one`, which lies over `0 ⟶ 2`, does not factor through it, so it is not
strongly cartesian.
-/

namespace CategoryTheory

open Limits

/-- The category `left ⟶ one ⟵ right` over the ordered set `ℕ`, with `left`, `right`, `one` over
`0`, `1`, `2`. -/
def cospanOverNat : WalkingCospan ⥤ ℕ :=
  cospan (homOfLE (Nat.zero_le 2) : (0 : ℕ) ⟶ 2) (homOfLE (Nat.le_succ 1) : (1 : ℕ) ⟶ 2)

/-- No arrow `right ⟶ one` is strongly cartesian over an arrow of `ℕ`: the arrow `left ⟶ one`
does not factor through it. -/
theorem not_isStronglyCartesian_cospanOverNat {n : ℕ}
    (f : n ⟶ cospanOverNat.obj WalkingCospan.one)
    (φ : WalkingCospan.right ⟶ WalkingCospan.one) :
    ¬ cospanOverNat.IsStronglyCartesian f φ := by
  intro h
  have hn : cospanOverNat.obj WalkingCospan.right = n := IsHomLift.domain_eq _ f φ
  subst hn
  let g : cospanOverNat.obj WalkingCospan.left ⟶ cospanOverNat.obj WalkingCospan.right :=
    homOfLE zero_le_one
  have : cospanOverNat.IsHomLift (g ≫ f) WalkingCospan.Hom.inl := by
    rw [Subsingleton.elim (g ≫ f) (cospanOverNat.map WalkingCospan.Hom.inl)]
    infer_instance
  obtain ⟨χ, -, -⟩ := h.universal_property' g WalkingCospan.Hom.inl
  cases χ

/-- The arrow `right ⟶ one` is cartesian in the weak sense over the arrow `1 ⟶ 2` of `ℕ`. -/
theorem isCartesian_cospanOverNat (f : (1 : ℕ) ⟶ cospanOverNat.obj WalkingCospan.one)
    (φ : WalkingCospan.right ⟶ WalkingCospan.one) :
    cospanOverNat.IsCartesian f φ := by
  have hφ : cospanOverNat.IsHomLift f φ := by
    rw [Subsingleton.elim f (cospanOverNat.map φ)]
    exact .map φ
  refine ⟨fun {a'} φ' _ => ?_⟩
  have ha : cospanOverNat.obj a' = 1 := IsHomLift.domain_eq _ f φ'
  have ha' : a' = WalkingCospan.right := by
    rcases a' with _ | _ | _
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    · rfl
  subst ha'
  exact ⟨𝟙 _, ⟨IsHomLift.id rfl, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

end CategoryTheory
