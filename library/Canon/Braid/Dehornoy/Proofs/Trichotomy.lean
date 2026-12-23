import Canon.Braid.Dehornoy.Statements
import Canon.Lemmas.Braid.Dehornoy.Order

/-!
# Proof of Dehornoy's trichotomy

Every braid is exactly one of `σ`-positive, `σ`-negative and trivial. That at most one of the
three holds is Property A (`Braid.BraidGroup.IsSigmaPositive.ne_one`), proved by Larue's argument
on Artin's action on a free group; that at least one holds is Property C
(`Braid.BraidGroup.isSigmaPositive_or_isSigmaNegative_or_eq_one`), proved by handle reduction in
a finite Garside arena.
-/

namespace Braid

namespace BraidGroup

/-- Dehornoy's theorem: a braid is `σ`-positive, `σ`-negative or trivial, and exactly one of the
three holds.

Route: the source (Fenn, Greene, Rolfsen, Rourke, Wiest) quotes the theorem from Dehornoy and
recovers it with curve diagrams in the punctured disc: that at most one case holds from its
Proposition 4.1, that at least one holds from its Theorem 4.2. Departure: no topology is used
here. Exclusivity (Property A, in place of Proposition 4.1) is proved by Larue's argument: in
Artin's action on a free group a word that is positive for the index i maps the i-th generator
of the free group to an element whose reduced word ends with the inverse of that generator
(`Braid.getLast?_toWord_prod_artinLetter`, giving `Braid.BraidGroup.mk_mk_ne_one_of_pos`).
Comparison (Property C, in place of Theorem 4.2) is proved by a form of Dehornoy's handle
reduction. A word is read as a walk in the finite set of
the left divisors of a power of Garside's half twist in the positive braid monoid
(`Braid.PositiveBraidMonoid.exists_walk`, `Braid.PositiveBraidMonoid.arena`,
`Braid.PositiveBraidMonoid.finite_arena`); a handle, a subword that begins with a generator and
ends with its inverse or the other way round, is removed by moving one of these two letters
through the subword with the braid relations; and instead of Dehornoy's own termination argument the
handles are removed by well-founded induction on the vertices of the walk, which Property A
orders (`HandleReduction.exists_definite`, `Braid.BraidGroup.eq_one_or_exists_pos_of_walk`,
giving `Braid.BraidGroup.eq_one_or_exists_pos`). -/
theorem sigma_trichotomy_proved (n : ℕ) (β : BraidGroup n) :
    (β.IsSigmaPositive ∧ ¬β.IsSigmaNegative ∧ β ≠ 1) ∨
      (¬β.IsSigmaPositive ∧ β.IsSigmaNegative ∧ β ≠ 1) ∨
        (¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative ∧ β = 1) := by
  rcases isSigmaPositive_or_isSigmaNegative_or_eq_one β with h | h | h
  · exact Or.inl ⟨h, h.not_isSigmaNegative, h.ne_one⟩
  · exact Or.inr (Or.inl ⟨h.not_isSigmaPositive, h, h.ne_one⟩)
  · subst h
    exact Or.inr (Or.inr ⟨not_isSigmaPositive_one, not_isSigmaNegative_one, rfl⟩)

end BraidGroup

end Braid
