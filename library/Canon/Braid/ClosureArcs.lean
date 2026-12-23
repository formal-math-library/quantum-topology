import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.ZMod.Defs

/-!
# The arcs of the closure of a braid word: the model for the proof of planarity

A braid word on `n` strands is drawn from top to bottom, one crossing for each letter, and the
`n` ends at the bottom are joined to the `n` ends at the top by parallel arcs.  The rule for the
arcs of the picture is part of the definition of `Braid.closureDiagram`, in
`Canon/Braid/ClosureDiagram.lean`: the four ends of strands at the crossing of a letter are
numbered, and each end is joined to an end at the next or at the previous crossing on the same
strand position.

That the rule pairs the ends, and that the arcs can be drawn in the plane, has to be known before
the diagram is defined.  This file therefore states the rule once more, letter for letter, in
the namespace `Braid.ClosureModel`, and proves the pairing here; the planarity is proved in
`Canon/Lemmas/Braid/ClosureDiagram/Planar.lean`.  The theorem `Braid.closureEdge_eq_model` of
the definitions file identifies the two statements of the rule.

## Main definitions

* `Braid.ClosureModel.closureEdge w`: the pairing of the ends of strands at the crossings of the
  closure of the braid word `w` by its arcs.

## Main statements

* `Braid.ClosureModel.closureEdge_closureEdge`, `Braid.ClosureModel.closureEdge_ne`: the arcs
  pair the ends.
-/

namespace Braid.ClosureModel

variable {n : ℕ}

/-- The indices of the letters of the word `w` that cross at the strand position `p`, in the
order of the word: the letter with index `i` crosses at the positions `i` and `i + 1`. -/
def lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => p = (w.get j).1.val ∨ p = (w.get j).1.val + 1

/-- The next letter of the word that crosses at the strand position `p`, going down the braid
and from the bottom back to the top, as a permutation of the indices of the letters; letters
that do not cross at `p` are left fixed. -/
def nextLetterAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) : Equiv.Perm (Fin w.length) :=
  (lettersAt w p).formPerm

/-- The strand position of a dart of the closed braid diagram. At the crossing of the letter with
index `i` the darts `0` and `1` lie at the position `i + 1`, to the right, and the darts `2` and
`3` at the position `i`, to the left. -/
def dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℕ :=
  if d.2 = 0 ∨ d.2 = 1 then (w.get d.1).1.val + 1 else (w.get d.1).1.val

/-- The dart of the crossing of the `j`-th letter that lies at the strand position `p`, below
the crossing if `below` is true and above it otherwise: the darts below are `0` on the right and
`3` on the left, the darts above are `1` on the right and `2` on the left. -/
def dartAt (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (p : ℕ) (below : Bool) : ZMod 4 :=
  if p = (w.get j).1.val then (if below then 3 else 2) else (if below then 0 else 1)

/-- The arcs of the closed braid diagram. A dart below a crossing is joined, along its strand
position, to the dart above the next crossing at that position; after the last such crossing the
arc runs around the closure to the first one. A dart above a crossing is joined in the same way
to the dart below the previous crossing at its position. -/
def closureEdge (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Fin w.length × ZMod 4 :=
  if d.2 = 0 ∨ d.2 = 3 then
    (nextLetterAt w (dartPosition w d) d.1,
      dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false)
  else
    ((nextLetterAt w (dartPosition w d)).symm d.1,
      dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true)

theorem mem_lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) (j : Fin w.length) :
    j ∈ lettersAt w p ↔ p = (w.get j).1.val ∨ p = (w.get j).1.val + 1 := by
  simp [lettersAt]

theorem mem_lettersAt_dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    d.1 ∈ lettersAt w (dartPosition w d) := by
  rw [mem_lettersAt]
  unfold dartPosition
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem dartPosition_dartAt (w : List (Fin (n - 1) × Bool)) {j : Fin w.length} {p : ℕ}
    (h : j ∈ lettersAt w p) (below : Bool) : dartPosition w (j, dartAt w j p below) = p := by
  rw [mem_lettersAt] at h
  unfold dartPosition dartAt
  by_cases hp : p = (w.get j).1.val
  · cases below <;> simp [hp] <;> decide
  · have hp' : p = (w.get j).1.val + 1 := h.resolve_left hp
    cases below <;> simp [hp']

theorem dartAt_dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    dartAt w d.1 (dartPosition w d) (decide (d.2 = 0 ∨ d.2 = 3)) = d.2 := by
  obtain ⟨j, i⟩ := d
  have key : ∀ i : ZMod 4, (if i = 0 ∨ i = 1 then (if decide (i = 0 ∨ i = 3) then (0 : ZMod 4) else 1)
      else (if decide (i = 0 ∨ i = 3) then 3 else 2)) = i := by decide
  have h := key i
  unfold dartAt dartPosition
  by_cases hi : i = 0 ∨ i = 1
  · rw [if_pos hi] at h
    simp only [if_pos hi]
    rw [if_neg (by omega)]
    exact h
  · rw [if_neg hi] at h
    simp only [if_neg hi]
    exact h

theorem dartAt_below_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (p : ℕ)
    (below : Bool) : (dartAt w j p below = 0 ∨ dartAt w j p below = 3) ↔ below = true := by
  unfold dartAt
  split_ifs <;> simp_all <;> decide

/-- Following an arc of the closed braid diagram from its second end leads back to its first
end. -/
theorem closureEdge_closureEdge (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    closureEdge w (closureEdge w d) = d := by
  have hmem := mem_lettersAt_dartPosition w d
  by_cases hd : d.2 = 0 ∨ d.2 = 3
  · have h1 : closureEdge w d = (nextLetterAt w (dartPosition w d) d.1,
        dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false) := if_pos hd
    have hmem' : nextLetterAt w (dartPosition w d) d.1 ∈ lettersAt w (dartPosition w d) :=
      List.formPerm_mem_iff_mem.2 hmem
    have hpos := dartPosition_dartAt w hmem' false
    have hnot : ¬ (dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false = 0 ∨
        dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false = 3) := by
      rw [dartAt_below_iff]; simp
    rw [h1, closureEdge, if_neg hnot]
    simp only [hpos, Equiv.symm_apply_apply]
    have h2 := dartAt_dartPosition w d
    rw [decide_eq_true hd] at h2
    exact Prod.ext rfl h2
  · have h1 : closureEdge w d = ((nextLetterAt w (dartPosition w d)).symm d.1,
        dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true) :=
      if_neg hd
    have hmem' : (nextLetterAt w (dartPosition w d)).symm d.1 ∈ lettersAt w (dartPosition w d) := by
      apply List.formPerm_mem_iff_mem.1
      change nextLetterAt w (dartPosition w d) ((nextLetterAt w (dartPosition w d)).symm d.1) ∈ _
      rw [Equiv.apply_symm_apply]
      exact hmem
    have hpos := dartPosition_dartAt w hmem' true
    have hyes : dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true = 0 ∨
        dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true = 3 := by
      rw [dartAt_below_iff]
    rw [h1, closureEdge, if_pos hyes]
    simp only [hpos, Equiv.apply_symm_apply]
    have h2 := dartAt_dartPosition w d
    rw [decide_eq_false hd] at h2
    exact Prod.ext rfl h2

/-- An arc of the closed braid diagram joins a dart below a crossing to a dart above a
crossing. -/
theorem closureEdge_below_iff (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ((closureEdge w d).2 = 0 ∨ (closureEdge w d).2 = 3) ↔ ¬ (d.2 = 0 ∨ d.2 = 3) := by
  by_cases hd : d.2 = 0 ∨ d.2 = 3
  · have h1 : (closureEdge w d).2 =
        dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false := by
      rw [closureEdge, if_pos hd]
    rw [h1, dartAt_below_iff]
    simp [hd]
  · have h1 : (closureEdge w d).2 =
        dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true := by
      rw [closureEdge, if_neg hd]
    rw [h1, dartAt_below_iff]
    simp [hd]

/-- The two ends of an arc of the closed braid diagram are different darts: one lies below a
crossing and the other above one. -/
theorem closureEdge_ne (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    closureEdge w d ≠ d := by
  intro h
  have h2 := closureEdge_below_iff w d
  rw [h] at h2
  exact (iff_not_self h2)

end Braid.ClosureModel
