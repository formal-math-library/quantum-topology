import Canon.Data.Set.Elementary
import Mathlib.Data.Set.Card

namespace SetNotationAgreement

/-- `∅` denotes the empty set: Mathlib's `EmptyCollection.emptyCollection` at `Set α` has no
element, and it is the only set of `α` with no element.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem emptyCollection_agreement {α : Type*} :
    (∀ x : α, x ∉ (EmptyCollection.emptyCollection : Set α)) ∧
      ∀ A : Set α, (∀ x, x ∉ A) → A = EmptyCollection.emptyCollection := by
  refine ⟨fun x hx => hx, fun A hA => ?_⟩
  ext x
  exact ⟨fun hx => hA x hx, fun hx => hx.elim⟩

/-- `x ∈ A` means that `x` is an element of `A`, at the example attributed to the page,
`S = {−2, −1, 0, 1, 2}`: Mathlib's `Membership.mem` holds of exactly the integers from
`−2` to `2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem mem_value (x : ℤ) :
    Membership.mem ({-2, -1, 0, 1, 2} : Set ℤ) x ↔ -2 ≤ x ∧ x ≤ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `A ⊆ B` means that `A` is a subset of `B`, where `A` may be equal to `B`. Mathlib's `LE.le`
at `Set α` holds exactly when every element of `A` is in `B`. It holds of `A` and `A`, and it
holds both ways only between equal sets.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem le_agreement {α : Type*} (A B : Set α) :
    (LE.le A B ↔ ∀ x, x ∈ A → x ∈ B) ∧ LE.le A A ∧ (LE.le A B → LE.le B A → A = B) := by
  refine ⟨⟨fun h x hx => h hx, fun h x hx => h x hx⟩, fun x hx => hx, fun h₁ h₂ => ?_⟩
  ext x
  exact ⟨fun hx => h₁ hx, fun hx => h₂ hx⟩

/-- `A ⊊ B` means that `A` is a proper subset of `B`, that is `A ⊆ B` but `A ≠ B`: Mathlib's
`LT.lt` at `Set α` (the strict order of its Boolean algebra of sets) holds exactly then; so
exactly when `A ⊆ B` and some element of `B` is not in `A`; and never between `A` and `A`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem lt_agreement {α : Type*} (A B : Set α) :
    (LT.lt A B ↔ LE.le A B ∧ A ≠ B) ∧ (LT.lt A B ↔ LE.le A B ∧ ∃ x, x ∈ B ∧ x ∉ A) ∧
      ¬ LT.lt A A := by
  have hBA : ¬ LE.le B A ↔ ∃ x, x ∈ B ∧ x ∉ A := by
    constructor
    · intro h
      by_contra hne
      exact h fun x hx => by_contra fun hxA => hne ⟨x, hx, hxA⟩
    · rintro ⟨x, hxB, hxA⟩ h
      exact hxA (h hxB)
  have hne : LE.le A B → (A ≠ B ↔ ¬ LE.le B A) := by
    intro hAB
    constructor
    · intro hAneB hBA'
      exact hAneB ((le_agreement A B).2.2 hAB hBA')
    · rintro hBA' rfl
      exact hBA' ((le_agreement A A).2.1)
  refine ⟨?_, ?_, fun h => (lt_iff_le_not_ge.mp h).2 (lt_iff_le_not_ge.mp h).1⟩
  · rw [lt_iff_le_not_ge]
    exact ⟨fun h => ⟨h.1, (hne h.1).2 h.2⟩, fun h => ⟨h.1, (hne h.1).1 h.2⟩⟩
  · rw [lt_iff_le_not_ge, hBA]

/-- `A ∪ B` denotes the union of `A` and `B`: Mathlib's `Union.union` at `Set α` has as members
the elements of `A` or of `B`, and it is the only set with exactly those members.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem union_agreement {α : Type*} (A B : Set α) :
    (∀ x, x ∈ Union.union A B ↔ x ∈ A ∨ x ∈ B) ∧
      ∀ C : Set α, (∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B) → C = Union.union A B := by
  refine ⟨fun x => Iff.rfl, fun C hC => ?_⟩
  ext x
  exact hC x

/-- `A ∩ B` denotes the intersection of `A` and `B`: Mathlib's `Inter.inter` at `Set α` has as
members the elements of both `A` and `B`, and it is the only set with exactly those members.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem inter_agreement {α : Type*} (A B : Set α) :
    (∀ x, x ∈ Inter.inter A B ↔ x ∈ A ∧ x ∈ B) ∧
      ∀ C : Set α, (∀ x, x ∈ C ↔ x ∈ A ∧ x ∈ B) → C = Inter.inter A B := by
  refine ⟨fun x => Iff.rfl, fun C hC => ?_⟩
  ext x
  exact hC x

/-- `A \ B` denotes the set of all elements of `A` that are not in `B`: Mathlib's
`SDiff.sdiff` at `Set α` has exactly those members, and it is the only set that has.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem sdiff_agreement {α : Type*} (A B : Set α) :
    (∀ x, x ∈ SDiff.sdiff A B ↔ x ∈ A ∧ x ∉ B) ∧
      ∀ C : Set α, (∀ x, x ∈ C ↔ x ∈ A ∧ x ∉ B) → C = SDiff.sdiff A B := by
  refine ⟨fun x => Iff.rfl, fun C hC => ?_⟩
  ext x
  exact hC x

/-- Set-builder notation `{x : p x}`: Mathlib's `Set.ofPred p` has as members exactly the `x`
with `p x`, and it is the only set with exactly those members.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem ofPred_agreement {α : Type*} (p : α → Prop) :
    (∀ x, x ∈ Set.ofPred p ↔ p x) ∧ ∀ C : Set α, (∀ x, x ∈ C ↔ p x) → C = Set.ofPred p := by
  refine ⟨fun x => Iff.rfl, fun C hC => ?_⟩
  ext x
  exact hC x

/-- The page's example of set-builder notation with a condition: for `S = {−2, −1, 0, 1, 2}`,
`{x ∈ S : x is even} = {−2, 0, 2}`, with `Set.ofPred`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem ofPred_value :
    Set.ofPred (fun x : ℤ => x ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ Even x) = {-2, 0, 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Int.even_iff]
  omega

/-- The page's example of the image notation: for `S = {−2, −1, 0, 1, 2}`,
`{x² : x ∈ S} = {0, 1, 4}`, with Mathlib's `Set.image`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem image_value :
    Set.image (fun x : ℤ => x ^ 2) ({-2, -1, 0, 1, 2} : Set ℤ) = {0, 1, 4} := by
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩

/-- `|A|` is the size of a finite set `A`, by Mathlib's `Set.ncard`: the page's set
`S = {−2, −1, 0, 1, 2}` has size `5`, and `{x² : x ∈ S} = {0, 1, 4}` has size `3`, each element
counted once although five elements of `S` give its members.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem ncard_value :
    Set.ncard ({-2, -1, 0, 1, 2} : Set ℤ) = 5 ∧
      Set.ncard (Set.image (fun x : ℤ => x ^ 2) ({-2, -1, 0, 1, 2} : Set ℤ)) = 3 := by
  constructor
  · rw [show ({-2, -1, 0, 1, 2} : Set ℤ) = ((({-2, -1, 0, 1, 2} : Finset ℤ)) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    decide
  · rw [image_value,
      show ({0, 1, 4} : Set ℤ) = ((({0, 1, 4} : Finset ℤ)) : Set ℤ) by simp,
      Set.ncard_coe_finset]
    decide

/-- `|A|` for a finite set given as a `Finset`, by Mathlib's `Finset.card`: the page's `S` has
`5` elements and `{x² : x ∈ S}` has `3`; and for the finite set `S`, the `Finset.card` of its
`Finset` by `Set.Finite.toFinset` is `5`, the value of `Set.ncard`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Preliminaries,
'Sets and families', unnumbered (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem finsetCard_value :
    Finset.card ({-2, -1, 0, 1, 2} : Finset ℤ) = 5 ∧
      Finset.card (Finset.image (fun x : ℤ => x ^ 2) {-2, -1, 0, 1, 2}) = 3 ∧
      ∀ hS : ({-2, -1, 0, 1, 2} : Set ℤ).Finite, Finset.card hS.toFinset = 5 := by
  refine ⟨by decide, by decide, fun hS => ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hS]
  exact ncard_value.1

end SetNotationAgreement
