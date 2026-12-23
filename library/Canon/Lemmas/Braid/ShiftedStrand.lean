/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.Geometric

/-!
# The strands of a word moved to a block of strands

A word `w` on `n` strands, moved `s` places to the right among `N` strands
(`Braid.shiftLetter`), acts on the block of the strands `s, …, s + n - 1` as `w` does on its
`n` strands, and leaves the other strands where they are.

## Main results

* `Braid.strand_map_shiftLetter`, `Braid.strandPerm_map_shiftLetter_val`: a strand of the block
  is the corresponding strand of `w`, moved `s` places to the right.
* `Braid.strand_map_shiftLetter_of_notMem`, `Braid.strandPerm_map_shiftLetter_of_notMem`: a
  strand outside the block does not move.
-/

namespace Braid

variable {n N : ℕ}

/-- The half turn of a moved letter, on a point of the block. -/
theorem halfTurn_shiftLetter (s : ℕ) (h : s + n ≤ N) (x : Fin (n - 1) × Bool) {a : Fin N}
    {j : Fin n} (ha : a.val = s + j.val) (t : ℝ) :
    halfTurn (shiftLetter s h x) a t = (s : ℂ) + halfTurn x j t := by
  have hx : (shiftLetter s h x).1.val = s + x.1.val := rfl
  have hx2 : (shiftLetter s h x).2 = x.2 := rfl
  by_cases h1 : j.val = x.1.val
  · rw [halfTurn_left _ (show a.val = (shiftLetter s h x).1.val by rw [hx, ha, h1]),
      halfTurn_left x h1, hx, hx2]
    push_cast
    ring
  · by_cases h2 : j.val = x.1.val + 1
    · rw [halfTurn_right _ (show a.val = (shiftLetter s h x).1.val + 1 by rw [hx, ha, h2]; ring),
        halfTurn_right x h2, hx, hx2]
      push_cast
      ring
    · rw [halfTurn_other _ (show a.val ≠ (shiftLetter s h x).1.val by rw [hx, ha]; omega)
        (show a.val ≠ (shiftLetter s h x).1.val + 1 by rw [hx, ha]; omega),
        halfTurn_other x h1 h2, ha]
      push_cast
      ring

/-- The transposition of a moved letter, on a point of the block. -/
theorem adjSwap_shiftLetter_val (s : ℕ) (h : s + n ≤ N) (x : Fin (n - 1) × Bool) {a : Fin N}
    {j : Fin n} (ha : a.val = s + j.val) :
    (BraidGroup.adjSwap N (shiftLetter s h x).1 a).val =
      s + (BraidGroup.adjSwap n x.1 j).val := by
  have hx : (shiftLetter s h x).1.val = s + x.1.val := rfl
  by_cases h1 : j.val = x.1.val
  · rw [adjSwap_val_left _ (show a.val = (shiftLetter s h x).1.val by rw [hx, ha, h1]),
      adjSwap_val_left x.1 h1, hx]
    ring
  · by_cases h2 : j.val = x.1.val + 1
    · rw [adjSwap_val_right _
        (show a.val = (shiftLetter s h x).1.val + 1 by rw [hx, ha, h2]; ring),
        adjSwap_val_right x.1 h2, hx]
    · rw [adjSwap_val_other _ (show a.val ≠ (shiftLetter s h x).1.val by rw [hx, ha]; omega)
        (show a.val ≠ (shiftLetter s h x).1.val + 1 by rw [hx, ha]; omega),
        adjSwap_val_other x.1 h1 h2, ha]

/-- A strand of the block of a moved word is the strand of the word, moved `s` places to the
right. -/
theorem strand_map_shiftLetter (s : ℕ) (h : s + n ≤ N) (w : List (Fin (n - 1) × Bool))
    {a : Fin N} {j : Fin n} (ha : a.val = s + j.val) (t : ℝ) :
    strand (w.map (shiftLetter s h)) a t = (s : ℂ) + strand w j t := by
  induction w generalizing a j t with
  | nil =>
    rw [List.map_nil, strand_nil, strand_nil, ha]
    push_cast
    ring
  | cons x w ih =>
    rw [List.map_cons, strand_cons, strand_cons]
    split_ifs with ht
    · exact halfTurn_shiftLetter s h x ha t
    · exact ih (adjSwap_shiftLetter_val s h x ha) (t - 1)

/-- The permutation of the strands of a moved word, on the block. -/
theorem strandPerm_map_shiftLetter_val (s : ℕ) (h : s + n ≤ N) (w : List (Fin (n - 1) × Bool))
    {a : Fin N} {j : Fin n} (ha : a.val = s + j.val) :
    (strandPerm (w.map (shiftLetter s h)) a).val = s + (strandPerm w j).val := by
  induction w generalizing a j with
  | nil => simpa using ha
  | cons x w ih =>
    rw [List.map_cons, strandPerm_cons, strandPerm_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    exact ih (adjSwap_shiftLetter_val s h x ha)

/-- The transposition of a moved letter fixes the points outside the block. -/
theorem adjSwap_shiftLetter_of_notMem (s : ℕ) (h : s + n ≤ N) (x : Fin (n - 1) × Bool)
    {a : Fin N} (ha : a.val < s ∨ s + n ≤ a.val) :
    BraidGroup.adjSwap N (shiftLetter s h x).1 a = a := by
  have hx : (shiftLetter s h x).1.val = s + x.1.val := rfl
  have hlt := x.1.isLt
  exact Fin.ext (adjSwap_val_other _ (by rw [hx]; omega) (by rw [hx]; omega))

/-- A strand outside the block of a moved word does not move. -/
theorem strand_map_shiftLetter_of_notMem (s : ℕ) (h : s + n ≤ N)
    (w : List (Fin (n - 1) × Bool)) {a : Fin N} (ha : a.val < s ∨ s + n ≤ a.val) (t : ℝ) :
    strand (w.map (shiftLetter s h)) a t = (a.val : ℂ) := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    have hx : (shiftLetter s h x).1.val = s + x.1.val := rfl
    have hlt := x.1.isLt
    rw [List.map_cons, strand_cons]
    split_ifs with ht
    · exact halfTurn_other _ (by rw [hx]; omega) (by rw [hx]; omega) t
    · rw [adjSwap_shiftLetter_of_notMem s h x ha]
      exact ih (t - 1)

/-- The permutation of the strands of a moved word fixes the points outside the block. -/
theorem strandPerm_map_shiftLetter_of_notMem (s : ℕ) (h : s + n ≤ N)
    (w : List (Fin (n - 1) × Bool)) {a : Fin N} (ha : a.val < s ∨ s + n ≤ a.val) :
    strandPerm (w.map (shiftLetter s h)) a = a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, strandPerm_cons, Equiv.Perm.mul_apply,
      adjSwap_shiftLetter_of_notMem s h x ha, ih]

end Braid
