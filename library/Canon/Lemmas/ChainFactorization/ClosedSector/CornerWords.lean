/-
Based cyclic words and the words of corners at one circle.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleBlock
import Canon.Lemmas.ChainFactorization.ClosedSector.WordValues

/-!
# The corners of a based cyclic word

A based cyclic word with its first object repeated at the end is, without its first member, the
word of the corners of one circle; its intervals are then those of the open part of the generator.
Rotations, merged blocks and inserted units are computed on the corners.

* `ChainFactorization.ClosedWord.cornersEquiv`: words and indices of generators at one circle.
* `ChainFactorization.ClosedWord.cornersIso`: their intervals.
-/

universe u

namespace ChainFactorization.ClosedWord

open CellList

variable {L : Type u} (W : ClosedWord L)

/-- The word of corners. -/
abbrev corners : List L := W.1.tail

theorem length_corners : W.corners.length = W.size := by simp [corners, size]

theorem corners_ne_nil : W.corners ≠ [] :=
  List.ne_nil_of_length_pos (by have := W.one_le_size; rw [W.length_corners]; omega)

/-- The word with these corners. -/
def ofCorners (u : List L) (h : u ≠ []) : ClosedWord L :=
  ⟨u.getLast h :: u, by simp; exact List.length_pos_of_ne_nil h, by
    simp [List.getLast?_cons, List.getLast?_eq_some_getLast h]⟩

theorem getLast_corners_cons : W.corners.getLast W.corners_ne_nil :: W.corners = W.1 := by
  have h := W.2.2
  rw [List.head?_eq_some_head W.ne_nil, List.getLast?_eq_some_getLast W.ne_nil] at h
  conv_rhs => rw [← List.cons_head_tail W.ne_nil, Option.some.inj h]
  rw [List.getLast_tail]

variable (L) in
/-- **Based cyclic words are the words at one circle.** -/
def cornersEquiv : ClosedWord L ≃ Words (circleBoundary L) where
  toFun W := ⟨circleWord W.corners, fun _ => W.corners_ne_nil⟩
  invFun w := ofCorners (w.1 0) (w.2 0)
  left_inv W := Subtype.ext W.getLast_corners_cons
  right_inv w := Subtype.ext (funext fun c => by
    obtain rfl : c = 0 := Subsingleton.elim c 0
    rfl)

/-- The corner before another is the member of the word in its place. -/
theorem get_prevCorner_corners (k : Fin W.corners.length) :
    W.corners.get (prevCorner k) = W.1[k.val]'(by
      have := k.isLt; have := W.length_corners; have := W.length_eq; omega) := by
  have hlen := W.length_corners
  have hl := W.length_eq
  have hk := k.isLt
  have hp := prevCorner_add_one k
  have hq := (prevCorner k).isLt
  have e : W.1[(prevCorner k).val + 1]? = W.1[k.val]? := by
    rcases Nat.lt_or_ge ((prevCorner k).val + 1) W.size with h | h
    · rw [Nat.mod_eq_of_lt (h.trans_eq hlen.symm)] at hp
      rw [hp]
    · have h' : (prevCorner k).val + 1 = W.size := by omega
      rw [show (prevCorner k).val + 1 = W.corners.length by omega, Nat.mod_self] at hp
      rw [h', ← hp, W.getElem?_size]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e
  simpa [corners] using Option.some.inj e

/-- A corner is the member of the word after its place. -/
theorem get_corners (k : Fin W.corners.length) :
    W.corners.get k = W.1[k.val + 1]'(by
      have := k.isLt; have := W.length_corners; have := W.length_eq; omega) := by
  simp [corners]

/-- The intervals of a word are those of the open part at its corners. -/
def cornersIso : BoundaryIso (openBoundary (arcs W.1)) (circleTarget W.corners) where
  closed := finCongr rfl
  intervals := finCongr (by simp [openBoundary, length_arcs])
  src_eq o := by
    have ho : o.val < W.corners.length := o.isLt.trans_eq
      (W.length_arcs_val.trans W.length_corners.symm)
    have e : finCongr (by simp [openBoundary, length_arcs]) o =
        circleSlot W.corners ⟨o.val, ho⟩ := Fin.ext (by rw [val_circleSlot]; simp)
    rw [e]
    show Sum.elim _ _ ((cutSlot _ (circleWord W.corners)).symm (circleSlot _ _)) =
      ((arcs W.1).get o).1
    simp only [circleSlot, Equiv.symm_apply_apply, Sum.elim_inr]
    exact (W.get_prevCorner_corners ⟨o.val, ho⟩).trans
      (congrArg Prod.fst (List.getElem_zip (h := o.isLt))).symm
  tgt_eq o := by
    have ho : o.val < W.corners.length := o.isLt.trans_eq
      (W.length_arcs_val.trans W.length_corners.symm)
    have e : finCongr (by simp [openBoundary, length_arcs]) o =
        circleSlot W.corners ⟨o.val, ho⟩ := Fin.ext (by rw [val_circleSlot]; simp)
    rw [e]
    show Sum.elim _ _ ((cutSlot _ (circleWord W.corners)).symm (circleSlot _ _)) =
      ((arcs W.1).get o).2
    simp only [circleSlot, Equiv.symm_apply_apply, Sum.elim_inr]
    refine (W.get_corners ⟨o.val, ho⟩).trans (Eq.trans ?_
      (congrArg Prod.snd (List.getElem_zip (h := o.isLt))).symm)
    simp

theorem corners_rot : W.rot.corners = W.corners.rotate (W.size - 1) := by
  have hl := W.length_eq
  have h1 := W.one_le_size
  refine List.ext_getElem (by simp [corners, rot]) fun k h h' => ?_
  have hk : k < W.size := by simpa [corners, rot, hl] using h
  rw [List.getElem_rotate]
  simp only [corners, rot, List.tail_cons, List.getElem_dropLast, List.getElem_tail,
    List.length_tail]
  refine Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (Eq.trans ?_
    (List.getElem?_eq_getElem _)))
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show W.1.length - 1 = W.size by omega, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
      show W.size - 1 + 1 = W.size by omega, W.getElem?_size]
  · rw [show W.1.length - 1 = W.size by omega,
      show k + (W.size - 1) = k - 1 + W.size by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show k - 1 + 1 = k by omega]

/-- The corners left by a merged block. -/
theorem corners_merge (i s : ℕ) (h : i + s ≤ W.size) (hs : 1 ≤ i + s) :
    (W.merge i s h).corners = blockWord W.corners i s := by
  have hl := W.length_eq
  simp only [corners, merge, outer, blockWord]
  rw [List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)), List.drop_tail,
    show i + s - 1 + 1 = i + s by omega]
  refine congrArg (· ++ _) ?_
  cases hW : W.1 with
  | nil => exact absurd hW W.ne_nil
  | cons a l => simp

end ChainFactorization.ClosedWord
