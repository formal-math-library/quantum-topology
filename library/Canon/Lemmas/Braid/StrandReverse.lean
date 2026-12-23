/-
The mirror image of a strand of a word is a strand of the reversed word.
-/
import Canon.Lemmas.Braid.GeometricSymmetry

/-!
# The strands of the reversed word

Reading a word backwards, with the same letters, reflects its geometric braid in a horizontal
plane and in the plane of the picture at the same time: the mirror image, in the plane of the
picture, of the strand of `w` that starts at `k` is the strand of the reversed word that starts
where the strand of `w` ends, run through backwards.

## Main statements

* `Braid.strandPerm_map_not`: replacing every letter by its inverse does not change the
  permutation of the strands.
* `Braid.strandPerm_reverse`: the permutation of the strands of the reversed word is the inverse
  permutation.
* `Braid.conj_strand`, `Braid.strand_reverse`: the mirror image of a strand is a strand of the
  reversed word.
-/

namespace Braid

variable {n : ℕ}

/-- Replacing every letter of a word by its inverse does not change the permutation of the
strands. -/
theorem strandPerm_map_not (w : List (Fin (n - 1) × Bool)) :
    strandPerm (w.map fun a => (a.1, !a.2)) = strandPerm w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, strandPerm_cons, strandPerm_cons, ih]

/-- The reversed word is the inverse of the word in which every letter is replaced by its
inverse. -/
theorem invRev_map_not (w : List (Fin (n - 1) × Bool)) :
    FreeGroup.invRev (w.map fun a => (a.1, !a.2)) = w.reverse := by
  unfold FreeGroup.invRev
  rw [List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun a _ => by simp

/-- The permutation of the strands of the reversed word is the inverse of the permutation of
the strands of the word. -/
theorem strandPerm_reverse (w : List (Fin (n - 1) × Bool)) :
    strandPerm w.reverse = (strandPerm w)⁻¹ := by
  rw [← invRev_map_not, strandPerm_invRev, strandPerm_map_not]

/-- **The mirror image of a strand.**  The mirror image, in the plane of the picture, of the
strand of the word `w` that starts at `k` is the strand of the reversed word that starts at the
point where the strand of `w` ends, run through from the bottom to the top. -/
theorem conj_strand (w : List (Fin (n - 1) × Bool)) (k : Fin n) (d : ℝ) :
    (starRingEnd ℂ) (strand w k d) = strand w.reverse (strandPerm w k) (w.length - d) := by
  have h := strand_invRev (w.map fun a => (a.1, !a.2)) k (w.length - d)
  rw [invRev_map_not, strandPerm_map_not, List.length_map, sub_sub_cancel, strand_map_not] at h
  exact h.symm

/-- The strand of the reversed word that starts where the strand of `w` from `k` ends is the
mirror image, in the plane of the picture, of that strand run through from the bottom to the
top. -/
theorem strand_reverse (w : List (Fin (n - 1) × Bool)) (k : Fin n) (d : ℝ) :
    strand w.reverse (strandPerm w k) d = (starRingEnd ℂ) (strand w k (w.length - d)) := by
  rw [conj_strand, sub_sub_cancel]

end Braid
