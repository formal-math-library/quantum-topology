/-
The Jones polynomial of the braid words that close to prime links with the Jones polynomial of an
unlink.
-/
import Canon.Lemmas.Braid.TrivialJonesFan
import Canon.Lemmas.ColoredJones.TrivialJonesChain
import Canon.Lemmas.JonesUnknot.Overlap
import Canon.Lemmas.JonesUnknot.PartialTrace

/-!
# The Jones polynomial of the words `fanWord n j`

The word `Braid.TrivialJones.ringWord` on seven strands has a trefoil that runs around its first two
strands.  If its last five strands are closed up, the operator that is left on the first two strands
for the colour `2` is a scalar, as the kernel finds by evaluation on lists of integers.  So a braid
word with `ringWord` put on its last two strands has the Jones polynomial of the word times
`-t ^ (1 / 2) - t ^ (-1 / 2)`, and the closure of `Braid.TrivialJones.fanWord n j` has the Jones
polynomial of the trivial link with `j + 2` components.

* `Braid.TrivialJones.normalized_two_pairSum_ringWord`: a word with `ringWord` on its last two
  strands.
* `Braid.TrivialJones.jones_closureDiagram_fanWord`: the Jones polynomial of the closure of
  `fanWord n j`.
-/

open LaurentPolynomial

namespace Braid

namespace TrivialJones

open JonesEval ColoredJones JonesUnknot

/-- The partial trace of `ringWord` over its last five strands, at two basis vectors of the first
two strands, is `y ^ 36 * (1 + y ^ 2)` if they agree, and zero otherwise. -/
theorem partialTrace_ringWord (b c : Bool) : ∀ l ∈ paths 2,
    ∀ a ∈ padd (partialTrace 5 (letters (m := 2 + 5) ringWord) [b, c] l)
      (pneg (if [b, c] = l then List.replicate 36 0 ++ [1, 0, 1] else [])), a = 0 := by
  cases b <;> cases c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The partial trace of the operator of `ringWord` over its last five strands is a scalar. -/
theorem sum_braidMatrix_ringWord (x y : Fin 2 → Fin 2) :
    ∑ t : Fin 5 → Fin 2, braidMatrix 2 (2 + 5) ringWord (Fin.append x t) (Fin.append y t) *
      T (-(2 * ((((2 : ℕ) : ℤ) - 1) * (5 : ℕ) - 2 * ∑ j, ((t j : ℕ) : ℤ)))) =
      if x = y then T 6 * (T 2 + T (-2)) else 0 := by
  obtain ⟨l, hl, rfl⟩ := exists_mem_paths x
  obtain ⟨l', hl', rfl⟩ := exists_mem_paths y
  have h : interp (T 2 : ℤ[T;T⁻¹]) (partialTrace 5 (letters (m := 2 + 5) ringWord) l l') =
      interp (T 2) (if l = l' then List.replicate 36 0 ++ [1, 0, 1] else []) := by
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.1 (length_of_mem_paths hl)
    have h := interp_eq_zero (T 2 : ℤ[T;T⁻¹]) (partialTrace_ringWord b c l' hl')
    rwa [interp_padd, interp_pneg, add_neg_eq_zero] at h
  have hw : weight (letters (m := 2 + 5) ringWord) = 58 := by decide
  have hinj : ∀ l ∈ paths 2, ∀ l' ∈ paths 2, stateOf 2 l = stateOf 2 l' → l = l' := by decide
  have key := sum_braidMatrix_two_append (r := 2) (n := 5) ringWord (length_of_mem_paths hl)
    (length_of_mem_paths hl')
  rw [h, hw] at key
  rw [key]
  by_cases hll : l = l'
  · rw [if_pos hll, if_pos (congrArg _ hll), interp_replicate_append, T_pow, ← mul_assoc, ← T_add,
      mul_add, ← T_add, ← T_add]
    simp [mul_add, ← T_add]
    exact add_comm _ _
  · rw [if_neg hll, if_neg fun h' => hll (hinj l hl l' hl' h'), interp_nil, mul_zero]

/-- **A trefoil around two strands.**  The coloured Jones polynomial for the colour `2` of a word
with `ringWord` put on its last two strands is `T² + T⁻²` times that of the word. -/
theorem normalized_two_pairSum_ringWord {m : ℕ} (w : List (Fin (m + 2 - 1) × Bool)) :
    normalized 2 (m + 5 + 2) (pairSum w ringWord) =
      (T 2 + T (-2)) * normalized 2 (m + 2) w := by
  have he : wordExponent (m := 2 + 5) ringWord = -2 := by decide
  have h := normalized_append_map_shiftLetter (m := m) (r := 2) (n := 5) 2 (by omega) w ringWord
    sum_braidMatrix_ringWord
  rw [he, ← mul_assoc, ← T_add] at h
  refine Eq.trans h ?_
  norm_num

/-- The coloured Jones polynomial for the colour `2` of the word `fanWord n j` is
`(T² + T⁻²) ^ (j + 1)`. -/
theorem normalized_two_fanWord (n j : ℕ) :
    normalized 2 (6 + 5 * j + 2) (fanWord n j) = (T 2 + T (-2)) ^ (j + 1) := by
  induction j with
  | zero =>
    rw [pow_one]
    exact normalized_two_blockWord_eq n
  | succ j ih =>
    rw [pow_succ', ← ih]
    exact normalized_two_pairSum_ringWord (fanWord n j)

/-- **The Jones polynomial of the closure of `fanWord n j`** is the Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)` of the trivial link with `j + 2` components. -/
theorem jones_closureDiagram_fanWord (n j : ℕ) :
    LinkPoly.jones (closureDiagram (fanWord n j)) (closureOrientation (fanWord n j)) =
      (-T 1 - T (-1)) ^ (j + 1) :=
  jones_closureDiagram_eq_pow (n := 6 + 5 * j + 1) (normalized_two_fanWord n j)

end TrivialJones

end Braid
