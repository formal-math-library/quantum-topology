import Canon.Braid.Dehornoy
import Canon.OrderedGroup.Orderable
import Mathlib.Computability.Partrec
import Mathlib.Data.Set.Countable

/-!
# The Dehornoy ordering of the braid groups: statements

Dehornoy's trichotomy; the left-orderability of the braid groups through the Dehornoy ordering,
with the computability of that ordering and the uncountably many left-orderings from three
strands on; the failure of bi-orderability from three strands on; and the solution of the word
problem that the ordering gives.
-/

namespace Braid

namespace BraidGroup

/-- Dehornoy's theorem: a braid is `σ`-positive, `σ`-negative or trivial, and exactly one of the
three holds.

Catalogue: qt-thm-dehornoy-trichotomy
First proved or stated (we believe): Dehornoy (1994), Braid groups and left distributive operations [trichotomy with unboundedly many strands]; Larue (1994), Left-distributive and left-distributive idempotent algebras [n-strand words, earlier by Laver, unpublished]. -/
theorem sigma_trichotomy (n : ℕ) (β : BraidGroup n) :
    (β.IsSigmaPositive ∧ ¬β.IsSigmaNegative ∧ β ≠ 1) ∨
      (¬β.IsSigmaPositive ∧ β.IsSigmaNegative ∧ β ≠ 1) ∨
        (¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative ∧ β = 1) := sorry

/-- The braid group is left-orderable for every number `n` of strands, and the Dehornoy ordering
is a left-ordering of it: a strict total order that is invariant under multiplication on the
left. The Dehornoy ordering is computable: a computable function decides, from two words in the
Artin generators of `B_n` and their inverses, whether the braid of the first word is smaller than
the braid of the second. From three strands on, the braid group is left-orderable in uncountably
many ways: its strict total orders invariant under multiplication on the left form an
uncountable set. On at most two strands the braid group is trivial or infinite cyclic and has at
most two such orders. A word is handed to the function as the list of its letters, a letter
being the index of a generator together with the flag `true` for the generator and `false` for
its inverse; the braid of a word is the product of its letters.

Catalogue: qt-thm-braid-groups-are-left-orderable
Convention: the count of left-orderings is stated for 3 ≤ n, as it fails otherwise: the braid groups on at most one strand are trivial and the braid group on two strands is infinite cyclic, with one and two left-orderings.
First proved or stated (we believe): Dehornoy (1994), Braid groups and left distributive operations [ordering and decidability, via B_∞]; Larue (1994), Left-distributive and left-distributive idempotent algebras [description by words on n strands]; Short, Wiest (2000), Orderings of mapping class groups after Thurston [uncountably many left-orderings for n≥3]. -/
theorem dehornoyLT_isStrictTotalOrder (n : ℕ) :
    IsStrictTotalOrder (BraidGroup n) DehornoyLT ∧
      (∀ α β β' : BraidGroup n, DehornoyLT β β' → DehornoyLT (α * β) (α * β')) ∧
        Group.LeftOrderable (BraidGroup n) ∧
          (∃ f : List (ℕ × Bool) → List (ℕ × Bool) → Bool,
            Computable₂ f ∧
              ∀ (w w' : List (Fin (n - 1) × Bool)) (β β' : BraidGroup n),
                (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β →
                  (w'.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β' →
                    (f (w.map (Prod.map Fin.val id)) (w'.map (Prod.map Fin.val id)) = true ↔
                      DehornoyLT β β')) ∧
            (3 ≤ n →
              ¬Set.Countable {lt : BraidGroup n → BraidGroup n → Prop |
                IsStrictTotalOrder (BraidGroup n) lt ∧
                  ∀ α β β' : BraidGroup n, lt β β' → lt (α * β) (α * β')}) := sorry

/-- The braid group on two strands is bi-orderable; from three strands on the braid group is not
bi-orderable, and the Dehornoy ordering is not invariant under multiplication on the right.
For two neighbouring generators `σ_i`, `σ_j` with `j = i + 1`, conjugation by `σ_i σ_j σ_i`
sends the braid `σ_i σ_j⁻¹` to `σ_j σ_i⁻¹`, which is its inverse, and the two braids are distinct.

Catalogue: qt-prop-braid-groups-are-not-bi-orderable
First proved or stated (we believe): Neuwirth (1974), The status of some problems related to knot groups [noted there; attributed to N. Smythe by Rolfsen (2010)]; Rolfsen, Zhu (1998), Braids, orderings and zero divisors [published proof]. -/
theorem biOrderable_two_and_not_biOrderable_of_three_le :
    Group.BiOrderable (BraidGroup 2) ∧
      (∀ n : ℕ, 3 ≤ n → ¬Group.BiOrderable (BraidGroup n)) ∧
        (∀ n : ℕ, 3 ≤ n →
          ∃ β β' γ : BraidGroup n, DehornoyLT β β' ∧ ¬DehornoyLT (β * γ) (β' * γ)) ∧
          ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 1 = j.val →
            σ i * σ j * σ i * (σ i * (σ j)⁻¹) * (σ i * σ j * σ i)⁻¹ =
                (σ j * (σ i)⁻¹ : BraidGroup n) ∧
              (σ i * (σ j)⁻¹ : BraidGroup n) ≠ σ j * (σ i)⁻¹ := sorry

/-- The Dehornoy ordering solves the word problem of the braid groups. The ordering is a strict
total order invariant under multiplication on the left, whose positive elements are the
`σ`-positive braids, and every braid is exactly one of trivial, `σ`-positive, `σ`-negative. There
is a computable function that, from the number `n` of strands and a word in the Artin generators
of `B_n` and their inverses, returns `0` when the word represents the trivial braid, `1` when it
represents a `σ`-positive braid and `-1` when it represents a `σ`-negative braid. The word is
handed to the function as the list of its letters, a letter being the index of a generator
together with the flag `true` for the generator and `false` for its inverse; the braid that the
word represents is the product of its letters.

Catalogue: qt-thm-dehornoy-s-algorithm-for-the-braid-group-word-problem
Convention: only the decidability claim is stated; the source's remark on cost, which compares this solution (exponential in the length of the word) with the solution (G1)–(G6) of another result (quadratic), is left with that comparison.
First proved or stated (we believe): Dehornoy (1994), Braid groups and left distributive operations [ordering and effective comparison in B_∞]; Larue (1994), Left-distributive and left-distributive idempotent algebras [n-strand trichotomy and sign criterion]. -/
theorem dehornoy_word_problem :
    (∀ n : ℕ,
        IsStrictTotalOrder (BraidGroup n) DehornoyLT ∧
          (∀ α β β' : BraidGroup n, DehornoyLT β β' → DehornoyLT (α * β) (α * β')) ∧
            (∀ β : BraidGroup n, DehornoyLT 1 β ↔ β.IsSigmaPositive) ∧
              ∀ β : BraidGroup n,
                (β = 1 ∧ ¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) ∨
                  (β ≠ 1 ∧ β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) ∨
                    (β ≠ 1 ∧ ¬β.IsSigmaPositive ∧ β.IsSigmaNegative)) ∧
      ∃ f : ℕ → List (ℕ × Bool) → ℤ,
        Computable₂ f ∧
          ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (β : BraidGroup n),
            (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β →
              (f n (w.map (Prod.map Fin.val id)) = 0 ↔ β = 1) ∧
                (f n (w.map (Prod.map Fin.val id)) = 1 ↔ β.IsSigmaPositive) ∧
                  (f n (w.map (Prod.map Fin.val id)) = -1 ↔ β.IsSigmaNegative) ∧
                    (f n (w.map (Prod.map Fin.val id)) = 0 ↔
                      ¬β.IsSigmaPositive ∧ ¬β.IsSigmaNegative) := sorry

end BraidGroup

end Braid
