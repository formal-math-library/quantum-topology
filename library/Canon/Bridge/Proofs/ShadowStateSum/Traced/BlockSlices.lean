import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockMeets

/-!
# The slices that put in one staple

Among arcs with one moving end a staple is carried over no end or over one: its slices are then
a minimum, and in the second case one crossing after it.

## Main results

* `Canon.ShadowRow.endsBetween_eq_nil_of_forall_not`, `Canon.ShadowRow.endsBetween_eq_singleton`:
  the ends over which a staple is carried;
* `Canon.ShadowRow.slices_insertWord_nil`, `Canon.ShadowRow.slices_insertWord_singleton`.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture
open Canon.CraneYetter (slotRank)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
variable (P : BlockPattern) (colour : Fin 10 → κ) {J : Set (Fin 10)}
variable {j : Fin 10} {js : List (Fin 10)} {q : Fin 10 × Bool}

/-- An end between those of an arc is one over which it is carried. -/
theorem mem_endsBetween_of_isEndBetween (hnd : js.Nodup) (hq : q ∈ stapleEnds P js)
    (hb : IsEndBetween P.endAt j q.1 q.2) : q ∈ endsBetween P j (stapleEnds P js) := by
  have hlr : endRank P (leftEnd P j) < endRank P q ∧ endRank P q < endRank P (rightEnd P j) := by
    obtain ⟨i, e⟩ := q
    simp only [IsEndBetween] at hb
    simp only [endRank, leftEnd, rightEnd]
    by_cases hd : slotRank (P.endAt j true) < slotRank (P.endAt j false) <;>
      simp [hd] <;> omega
  rw [← ends_split P j (stapleEnds P js), List.mem_append, List.mem_append] at hq
  rcases hq with h | h | h
  · simp only [endsBefore] at h
    exact absurd (by simpa using List.mem_takeWhile_imp h) hlr.1.not_gt
  · exact h
  · refine absurd hlr.2 (not_lt.2 ?_)
    have hs := (pairwise_stapleEnds P hnd).sublist
      ((List.dropWhile_sublist fun y => endRank P y < endRank P (leftEnd P j)))
    simp only [endsAfter] at h
    revert h hs
    generalize (stapleEnds P js).dropWhile _ = D
    intro h hs
    induction D with
    | nil => simp at h
    | cons y D ih =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hs
      by_cases hy : endRank P y < endRank P (rightEnd P j)
      · rw [List.dropWhile_cons_of_pos (by simpa using hy)] at h
        exact ih h h₂
      · rw [List.dropWhile_cons_of_neg (by simpa using hy)] at h
        rcases List.mem_cons.1 h with rfl | h
        · omega
        · have := h₁ q h; omega

/-- Without a meet a staple is carried over nothing. -/
theorem endsBetween_eq_nil_of_forall_not (hj : j ∈ J) (hjs : ∀ i ∈ js, i ∈ J) (hnot : j ∉ js)
    (hnd : js.Nodup) (hrank : ∀ i ∈ js, P.rank j ≤ P.rank i)
    (h : ∀ i e, ¬EndMeet P J j i e) : endsBetween P j (stapleEnds P js) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun q hq =>
    h q.1 q.2 (endMeet_of_mem_endsBetween hj hjs hnot hnd hrank hq)

theorem nodup_stapleEnds (hnd : js.Nodup) : (stapleEnds P js).Nodup :=
  (pairwise_stapleEnds P hnd).imp fun {a b} h (e : a = b) => absurd (e ▸ h) (lt_irrefl _)

/-- Round the moving end a staple is carried over the end of it. -/
theorem endsBetween_eq_singleton {u : Fin 10} {eu : Bool} (hjs : ∀ i ∈ js, i ∈ J)
    (hnot : j ∉ js) (hnd : js.Nodup) (hrank : ∀ i ∈ js, P.rank j ≤ P.rank i)
    (honly : ∀ i e, EndMeet P J j i e → i = u ∧ e = eu) (h : EndMeet P J j u eu) (hu : u ∈ js) :
    endsBetween P j (stapleEnds P js) = [(u, eu)] := by
  have hmem := mem_endsBetween_of_isEndBetween P (q := (u, eu)) hnd
    ((mem_stapleEnds P).2 hu) h.between
  have hnd' : (endsBetween P j (stapleEnds P js)).Nodup :=
    (nodup_stapleEnds P hnd).sublist
      ((List.takeWhile_sublist _).trans (List.dropWhile_sublist _))
  have heq : ∀ q ∈ endsBetween P j (stapleEnds P js), q = (u, eu) := fun q hq =>
    Prod.ext_iff.2 (honly q.1 q.2 (endMeet_of_mem_endsBetween h.over_mem hjs hnot hnd hrank hq))
  revert hmem hnd' heq
  rcases endsBetween P j (stapleEnds P js) with - | ⟨a, - | ⟨b, l⟩⟩ <;> intro hmem hnd' heq
  · simp at hmem
  · simp [heq a (by simp)]
  · simp [heq a (by simp), heq b (by simp)] at hnd'

/-- The other ends are carried nowhere. -/
theorem notMem_endsBefore_endsAfter (hnd : js.Nodup)
    (hq : q ∈ endsBetween P j (stapleEnds P js)) :
    q ∉ endsBefore P j (stapleEnds P js) ∧ q ∉ endsAfter P j (stapleEnds P js) := by
  have := nodup_stapleEnds P hnd
  rw [← ends_split P j (stapleEnds P js), List.nodup_append, List.nodup_append] at this
  exact ⟨fun h => this.2.2 q h q (List.mem_append_left _ hq) rfl,
    fun h => this.2.1.2.2 q hq q h rfl⟩

theorem arcEndOf_leftEnd_flip :
    (arcEndOf colour (leftEnd P j)).flip = arcEndOf colour (rightEnd P j) := rfl

/-- A staple is a minimum, then carried over the ends between its own. -/
theorem slices_insertWord (S : List (Fin 10 × Bool)) :
    (insertWord (Coupon := Coupon) P colour j S).slices =
      ⟨(endsBefore P j S).map (arcEndOf colour), .cup (arcEndOf colour (leftEnd P j)),
          (endsBetween P j S).map (arcEndOf colour) ++ (endsAfter P j S).map (arcEndOf colour)⟩ ::
        (carryWord (Coupon := Coupon) (arcEndOf colour (rightEnd P j))
          ((endsBetween P j S).map fun q =>
            (arcEndOf colour q, decide (P.layer q.1 < P.layer j)))).slices.map
          (Slice.whisker · ((endsBefore P j S).map (arcEndOf colour) ++
            [arcEndOf colour (leftEnd P j)]) ((endsAfter P j S).map (arcEndOf colour))) := by
  unfold insertWord
  simp [SlicedTangle.copy, SlicedTangle.comp, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, ofGenerator, Slice.whisker, Function.comp_def,
    arcEndOf_leftEnd_flip]

/-- A staple carried over nothing is a minimum. -/
theorem slices_insertWord_nil {S : List (Fin 10 × Bool)} (h : endsBetween P j S = []) :
    (insertWord (Coupon := Coupon) P colour j S).slices =
      [⟨(endsBefore P j S).map (arcEndOf colour), .cup (arcEndOf colour (leftEnd P j)),
        (endsAfter P j S).map (arcEndOf colour)⟩] := by
  rw [slices_insertWord, h]
  rfl

/-- A staple carried over one end is a minimum and a crossing. -/
theorem slices_insertWord_singleton {S : List (Fin 10 × Bool)} (h : endsBetween P j S = [q]) :
    (insertWord (Coupon := Coupon) P colour j S).slices =
      [⟨(endsBefore P j S).map (arcEndOf colour), .cup (arcEndOf colour (leftEnd P j)),
          arcEndOf colour q :: (endsAfter P j S).map (arcEndOf colour)⟩,
        ⟨(endsBefore P j S).map (arcEndOf colour) ++ [arcEndOf colour (leftEnd P j)],
          .crossing (arcEndOf colour (rightEnd P j)) (arcEndOf colour q)
            (decide (P.layer q.1 < P.layer j)),
          (endsAfter P j S).map (arcEndOf colour)⟩] := by
  rw [slices_insertWord, h]
  change _ :: List.map _ (carryWord _ [(_, _)]).slices = _
  simp [carryWord, ofGenerator, Slice.whisker, SlicedTangle.copy, SlicedTangle.whiskerRight]

end Canon.ShadowRow

end
