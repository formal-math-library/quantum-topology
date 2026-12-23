import Canon.Data.Set.Elementary
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

namespace SetElementary.NcardCheck

/-- For a set `A`: if `A` is finite, then `A` is in bijection with `Fin (Set.ncard A)`, the
`|A|` numbers `0, …, |A| − 1`, so that `Set.ncard A` is the number of its elements; and if `A`
is infinite, then `Set.ncard A = 0`. The source defines `|A|` for finite `A` only; the second
conjunct records Mathlib's value off that range.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
Preliminaries, 'Sets and families' (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem ncard_finite_equiv_fin_and_infinite_zero {α : Type*} (A : Set α) :
    (A.Finite → Nonempty (A ≃ Fin A.ncard)) ∧ (A.Infinite → A.ncard = 0) := by
  refine ⟨fun hA => ?_, fun hA => hA.ncard⟩
  have : Finite A := hA.to_subtype
  exact ⟨Finite.equivFinOfCardEq (Nat.card_coe_set_eq A)⟩

/-- The bijection of the first conjunct is not empty talk: the set `{0, 1, 2}` of natural numbers
is finite, and `Set.ncard` gives it the size `3`, so it is in bijection with `Fin 3`; the set
of all natural numbers is infinite and gets the value `0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
Preliminaries, 'Sets and families' (p. xiv).
Catalogue: nt-not-basic-set-theoretic-notation-2. -/
theorem ncard_finite_equiv_fin_and_infinite_zero_value :
    Set.ncard ({0, 1, 2} : Set ℕ) = 3 ∧ Nonempty (({0, 1, 2} : Set ℕ) ≃ Fin 3) ∧
      Set.ncard (Set.univ : Set ℕ) = 0 := by
  have h3 : Set.ncard ({0, 1, 2} : Set ℕ) = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  refine ⟨h3, ?_, (ncard_finite_equiv_fin_and_infinite_zero _).2 Set.infinite_univ⟩
  have h := (ncard_finite_equiv_fin_and_infinite_zero ({0, 1, 2} : Set ℕ)).1 (Set.toFinite _)
  rw [h3] at h
  exact h

end SetElementary.NcardCheck
