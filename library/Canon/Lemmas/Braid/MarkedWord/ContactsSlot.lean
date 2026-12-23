/-
The contacts of a marked braid word are its marked letters, with the slots of their strands.
-/
import Canon.Lemmas.Braid.MarkedWord.Data

/-!
# The contacts of a marked word, letter by letter

`Braid.MarkedWord.contacts w` is defined by recursion on the word. Here it is read off the word
directly: the contacts are the marked letters of `w`, in the order of the word, each with the
slots in which the strands at its left and at its right position start the word
(`Braid.MarkedWord.slotAt`).
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The slots of a later letter of a marked word are those in the word without its first letter,
exchanged by the first letter. -/
private theorem slotAt_succ_cons (a : Fin (n - 1) × (Bool ⊕ Fin k)) (w : MarkedWord n k)
    (l : Fin w.length) (b : Bool) :
    slotAt (a :: w) l.succ b = BraidGroup.adjSwap n a.1 (w.slotAt l b) := by
  have h : (strandPerm ((top (a :: w)).take (l.succ : Fin (w.length + 1)))).symm =
      (strandPerm (w.top.take l) * BraidGroup.adjSwap n a.1).symm := rfl
  unfold slotAt
  rw [h]
  change (BraidGroup.adjSwap n a.1).symm _ = _
  unfold BraidGroup.adjSwap
  rw [Equiv.symm_swap]
  rfl

/-- The contacts of a marked word are its marked letters, in the order of the word, each with the
slots in which the strands at its left and at its right position start the word. -/
theorem contacts_eq_filterMap (w : MarkedWord n k) :
    contacts w = (List.finRange w.length).filterMap fun l =>
      match (w.get l).2 with
      | Sum.inr j => some (j, w.slotAt l true, w.slotAt l false)
      | Sum.inl _ => none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    have hrange : List.finRange ((i, x) :: w).length =
        (0 : Fin (w.length + 1)) :: (List.finRange w.length).map Fin.succ :=
      List.finRange_succ
    have htail : (contacts w).map (relabelC (BraidGroup.adjSwap n i)) =
        ((List.finRange w.length).map Fin.succ).filterMap fun l : Fin ((i, x) :: w).length =>
          match (((i, x) :: w).get l).2 with
          | Sum.inr j => some (j, slotAt ((i, x) :: w) l true, slotAt ((i, x) :: w) l false)
          | Sum.inl _ => none := by
      rw [ih, List.map_filterMap, List.filterMap_map]
      refine List.filterMap_congr fun l _ => ?_
      have hget : (((i, x) :: w).get l.succ).2 = (w.get l).2 := rfl
      simp only [Function.comp_apply]
      rw [hget]
      cases (w.get l).2 with
      | inl b => rfl
      | inr j =>
        simp only [Option.map_some, relabelC, slotAt_succ_cons]
    rw [hrange, List.filterMap_cons, ← htail]
    cases x with
    | inl b => rfl
    | inr j => rfl

end MarkedWord

end Braid
