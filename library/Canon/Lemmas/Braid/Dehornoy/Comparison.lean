import Canon.Lemmas.Braid.Dehornoy.Arena
import Canon.Lemmas.Braid.Dehornoy.PropertyC

/-!
# Property C for the braid groups

Every braid is trivial, or represented by a `σ_i`-positive word for some `i`, or the inverse of
a braid represented by such a word: the comparison property of the Dehornoy ordering. It
follows from handle reduction in a finite arena
(`Braid.BraidGroup.eq_one_or_exists_pos_of_walk`), since every word can be walked inside the
set of left divisors of a power of the half twist of the positive braid monoid
(`Braid.PositiveBraidMonoid.exists_walk`).

Words are lists of letters; a letter is a pair of an index and a flag, where `true` marks a
generator and `false` the inverse of one, as for `FreeGroup.mk`.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- **Property C for words.** The braid of a word is trivial, or it is the braid of a
`σ_i`-positive word for some `i`, or its inverse is. -/
theorem mk_mk_eq_one_or_exists_pos (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk w) = 1 ∨
      (∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧
          mk n (FreeGroup.mk w') = mk n (FreeGroup.mk w)) ∨
      ∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧
          mk n (FreeGroup.mk w') = (mk n (FreeGroup.mk w))⁻¹ := by
  obtain ⟨r, a, b, hw⟩ := PositiveBraidMonoid.exists_walk n w
  exact eq_one_or_exists_pos_of_walk (PositiveBraidMonoid.arena n r)
    (PositiveBraidMonoid.finite_arena n r) hw

/-- **Property C.** Every braid is trivial, or represented by a `σ_i`-positive word for some
`i`, or the inverse of a braid represented by such a word. -/
theorem eq_one_or_exists_pos (β : BraidGroup n) :
    β = 1 ∨
      (∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧ mk n (FreeGroup.mk w') = β) ∨
      ∃ (i : Fin (n - 1)) (w' : List (Fin (n - 1) × Bool)),
        (i, true) ∈ w' ∧ (i, false) ∉ w' ∧ (∀ p ∈ w', i ≤ p.1) ∧
          mk n (FreeGroup.mk w') = β⁻¹ := by
  obtain ⟨g, rfl⟩ := mk_surjective n β
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  exact mk_mk_eq_one_or_exists_pos n w

end BraidGroup

end Braid
