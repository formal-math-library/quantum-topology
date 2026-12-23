/-
The ends of the arcs of two q-tangle diagrams side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks

/-!
# The ends of the arcs of two diagrams side by side

An arc of either part is continued straight up or down to the boundary of the whole. So it keeps
its two sides, and the number of its place is raised, for an arc of the right part, by the points
of the left part on that side.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.entryPlace_left`, `entryPlace_right`.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.exitPlace_left`, `exitPlace_right`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich

namespace QTangleDecomposition

variable {X Y Z : Type}

/-- An arc through a point of the top or bottom line at which it comes in enters there. -/
theorem entryPlace_of_mem (C : QTangleDecomposition Z) {z : Z} {side : Bool} {i : ℕ}
    (hm : (if side then 0 else C.levels.length, i) ∈ C.walk z)
    (hu : C.isUp (if side then 0 else C.levels.length, i) = !side) :
    C.entryPlace z = (side, i) := by
  cases side
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at hm hu
    have h := (C.bottom_mem_walk hm).2
    rw [hu, if_pos rfl] at h
    simp only [entryPlace, h, hu, Bool.not_true]
  · simp only [if_true, Bool.not_true] at hm hu
    have h := (C.top_mem_walk hm).2
    rw [hu, if_neg Bool.false_ne_true] at h
    simp only [entryPlace, h, hu, Bool.not_false]

/-- An arc through a point of the top or bottom line at which it goes out leaves there. -/
theorem exitPlace_of_mem (C : QTangleDecomposition Z) {z : Z} {side : Bool} {i : ℕ}
    (hm : (if side then 0 else C.levels.length, i) ∈ C.walk z)
    (hu : C.isUp (if side then 0 else C.levels.length, i) = side) :
    C.exitPlace z = (side, i) := by
  cases side
  · simp only [Bool.false_eq_true, if_false] at hm hu
    have h := (C.bottom_mem_walk hm).2
    rw [hu, if_neg Bool.false_ne_true] at h
    simp only [exitPlace, h, hu]
  · simp only [if_true] at hm hu
    have h := (C.top_mem_walk hm).2
    rw [hu, if_pos rfl] at h
    simp only [exitPlace, h, hu]

/-- The place in the boundary of two diagrams side by side of a boundary place of the right one. -/
def shiftPlace (A : QTangleDecomposition X) (e : Bool × ℕ) : Bool × ℕ :=
  (e.1, (Level.signList (if e.1 then A.top else A.bottom)).length + e.2)

variable {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X} {B : QTangleDecomposition Y}

/-- A straightened arc of one part lies on its component of the whole. -/
theorem IsBeside.subset_walk (h : D.IsBeside A B) {v : X ⊕ Y}
    (hv : Sum.elim A.closed B.closed v = false) : besideWalk A B v ⊆ D.walk v := by
  have ho := D.isOrbit_walk v
  rw [h.closed, hv, h.top, h.levels] at ho
  have hb : IsOrbit (QTangle.next? (A.top * B.top) (besideLevels A B))
      (QTangle.points (A.top * B.top) (besideLevels A B)).toFinset false (besideWalk A B v) := by
    have key : ∀ w, (QTangle.enters (A.top * B.top) (besideLevels A B) (w.headD (0, 0)) = true ∧
          w.map (QTangle.next? (A.top * B.top) (besideLevels A B)) = w.tail.map some ++ [none]) →
        ∀ hne : w ≠ [], w.Nodup →
          (∀ s ∈ w, s ∈ QTangle.points (A.top * B.top) (besideLevels A B)) →
          IsOrbit (QTangle.next? (A.top * B.top) (besideLevels A B))
            (QTangle.points (A.top * B.top) (besideLevels A B)).toFinset false w := by
      intro w hw hne hnd hsub
      refine ⟨hne, hnd, fun a ha => List.mem_toFinset.mpr (hsub a ha),
        fun _ => ⟨(QTangle.enters_iff_no_predecessor (joins_besideLevels A B)
          (hsub _ (List.head_mem hne))).mp (by rw [← headD_eq_head hne] at hw; exact hw.1), hw.2⟩,
        by simp⟩
    rcases v with x | y
    · refine key _ (besideWalk_inl_arc A B hv) (by simp [besideWalk, A.walk_ne_nil])
        (nodup_besideWalk_inl A B x) fun s hs => ?_
      rw [mem_besideWalk_inl] at hs
      rw [mem_points_besideLevels]
      exact ⟨hs.1, Or.inl ⟨hs.2.1, (A.walk_nodup x).2 _ hs.2.2⟩⟩
    · refine key _ (besideWalk_inr_arc A B hv) (by simp [besideWalk, B.walk_ne_nil])
        (nodup_besideWalk_inr A B y) fun s hs => ?_
      rw [mem_besideWalk_inr] at hs
      rw [mem_points_besideLevels]
      exact ⟨hs.1, Or.inr ⟨hs.2.1, (B.walk_nodup y).2 _ hs.2.2⟩⟩
  obtain ⟨a, ha, ha'⟩ : ∃ a, a ∈ D.walk v ∧ a ∈ besideWalk A B v := by
    rcases v with x | y
    · exact ⟨_, (h.walk_left x).subset (A.walk_head_mem x),
        List.mem_append_left _ (List.mem_append_right _ (A.walk_head_mem x))⟩
    · refine ⟨besideShift A ((B.walk y).headD (0, 0)),
        (h.walk_right y).subset (List.mem_map_of_mem (B.walk_head_mem y)), ?_⟩
      simp only [besideWalk, Sum.elim_inr, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map_of_mem (B.walk_head_mem y)))
  have hinj : IsPartialInjection (QTangle.next? (A.top * B.top) (besideLevels A B))
      (QTangle.points (A.top * B.top) (besideLevels A B)).toFinset :=
    QTangle.isPartialInjection_next? (joins_besideLevels A B)
  rw [(hb.sameLegs hinj ho ha' ha).2.1 rfl]
  exact fun _ hs => hs

/-- An arc of the left part has its boundary points in the whole. -/
theorem IsBeside.boundary_left (h : D.IsBeside A B) {x : X} (hc : A.closed x = false) {side : Bool}
    {i : ℕ} (hm : (if side then 0 else A.levels.length, i) ∈ A.walk x) :
    (if side then 0 else D.levels.length, i) ∈ D.walk (.inl x) ∧
      D.isUp (if side then 0 else D.levels.length, i) =
        A.isUp (if side then 0 else A.levels.length, i) := by
  have hlt := (mem_points_iff.mp ((A.walk_nodup x).2 _ hm)).2
  rw [h.length_levels]
  refine ⟨h.subset_walk (v := .inl x) hc ((mem_besideWalk_inl A B).mpr ?_), ?_⟩
  · cases side <;> simp [offset] at hm hlt ⊢ <;> exact ⟨hlt, hm⟩
  · unfold QTangleDecomposition.isUp
    rw [h.top, h.levels]
    cases side <;> simp at hm hlt ⊢ <;>
      rw [isUp_besideLevels_left A B (by omega) (by simpa [offset] using hlt)] <;>
      simp [QTangleDecomposition.isUp]

/-- An arc of the right part has its boundary points, moved to the right, in the whole. -/
theorem IsBeside.boundary_right (h : D.IsBeside A B) {y : Y} (hc : B.closed y = false)
    {side : Bool} {i : ℕ} (hm : (if side then 0 else B.levels.length, i) ∈ B.walk y) :
    (if side then 0 else D.levels.length,
        (Level.signList (if side then A.top else A.bottom)).length + i) ∈ D.walk (.inr y) ∧
      D.isUp (if side then 0 else D.levels.length,
          (Level.signList (if side then A.top else A.bottom)).length + i) =
        B.isUp (if side then 0 else B.levels.length, i) := by
  have htop : A.offset 0 = (Level.signList A.top).length := by simp [offset, QTangle.dirs]
  have hbot := offset_of_ge A (Nat.le_add_right A.levels.length B.levels.length)
  rw [h.length_levels]
  refine ⟨h.subset_walk (v := .inr y) hc ((mem_besideWalk_inr A B).mpr ?_), ?_⟩
  · cases side <;> simp at hm ⊢ <;> simp [htop, hbot, hm]
  · unfold QTangleDecomposition.isUp
    rw [h.top, h.levels]
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [← hbot, isUp_besideLevels_right A B le_rfl, Nat.add_sub_cancel_left]
      rfl
    · rw [← htop, isUp_besideLevels_right A B (Nat.zero_le _), Nat.zero_sub]
      rfl

/-- An arc of the left part enters the whole where it enters its part. -/
theorem IsBeside.entryPlace_left (h : D.IsBeside A B) {x : X} (hc : A.closed x = false) :
    D.entryPlace (.inl x) = A.entryPlace x := by
  have he := A.head_eq_of_entryPlace hc
  obtain ⟨hm, hu⟩ := h.boundary_left hc (he ▸ A.walk_head_mem x)
  exact D.entryPlace_of_mem hm (hu.trans ((congrArg A.isUp he).symm.trans (A.isUp_head x)))

/-- An arc of the left part leaves the whole where it leaves its part. -/
theorem IsBeside.exitPlace_left (h : D.IsBeside A B) {x : X} (hc : A.closed x = false) :
    D.exitPlace (.inl x) = A.exitPlace x := by
  have he := A.last_eq_of_exitPlace hc
  obtain ⟨hm, hu⟩ := h.boundary_left hc (he ▸ A.walk_last_mem x)
  exact D.exitPlace_of_mem hm (hu.trans ((congrArg A.isUp he).symm.trans (A.isUp_last x)))

/-- An arc of the right part enters the whole at the moved place. -/
theorem IsBeside.entryPlace_right (h : D.IsBeside A B) {y : Y} (hc : B.closed y = false) :
    D.entryPlace (.inr y) = shiftPlace A (B.entryPlace y) := by
  have he := B.head_eq_of_entryPlace hc
  obtain ⟨hm, hu⟩ := h.boundary_right hc (he ▸ B.walk_head_mem y)
  exact D.entryPlace_of_mem hm (hu.trans ((congrArg B.isUp he).symm.trans (B.isUp_head y)))

/-- An arc of the right part leaves the whole at the moved place. -/
theorem IsBeside.exitPlace_right (h : D.IsBeside A B) {y : Y} (hc : B.closed y = false) :
    D.exitPlace (.inr y) = shiftPlace A (B.exitPlace y) := by
  have he := B.last_eq_of_exitPlace hc
  obtain ⟨hm, hu⟩ := h.boundary_right hc (he ▸ B.walk_last_mem y)
  exact D.exitPlace_of_mem hm (hu.trans ((congrArg B.isUp he).symm.trans (B.isUp_last y)))

end QTangleDecomposition

end FiniteTypeFoundations

end
