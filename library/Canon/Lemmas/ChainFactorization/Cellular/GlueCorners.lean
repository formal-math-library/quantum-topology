/-
The circles of the glued boundaries of a pair of cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Mathlib.Data.List.TakeWhile

/-!
# The circles along which closed boundaries are glued

In a pair of cells the slots of the second one are odd and its circles do not see the first one.
So the corners along which an annulus is distributed depend on the second cell alone, and if that
is a surface they are different for different boundaries.

* `ChainFactorization.CellList.circleCorners_pairList`: the corners do not see the first cell.
* `ChainFactorization.CellList.exists_of_mem_circleCorners`: they are on the circle of the second
  cell.
* `ChainFactorization.CellList.glueClosed_pairList`: gluing a closed boundary sees only the second
  cell of the pair it is read in.
* `ChainFactorization.CellList.eq_of_mem_circleCorners`: different boundaries have different
  corners.
-/

universe u

namespace ChainFactorization

namespace CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L} (l : CellList α β) {r : CellList β γ}

variable (r) in
/-- The next slot around a component of the second cell of a pair. -/
theorem nextSlot_pairList_odd (a : ℕ) :
    nextSlot (pairList l r) (2 * a + 1) = 2 * r.next a + 1 := by
  have hR := next_filterMap (f := (2 * · + 1)) (fun a b h => by simpa using h)
    (fun x => (some ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl) :
      Option (PairItem α β γ)))
    (fun x => by cases x <;> simp [mapSlots, mapIndex, word]) r
  have hL := next_filterMap (f := (2 * ·)) (fun a b h => by simpa using h)
    (fun x => (some ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr) :
      Option (PairItem α β γ)))
    (fun x => by cases x <;> simp [mapSlots, mapIndex, word]) l
  rw [nextSlot, pairList, List.map_append, List.prod_append, Equiv.Perm.mul_apply]
  simp only [List.filterMap_eq_map'] at hR hL
  rw [hL.2 _ fun b => by omega, hR.1]
  rfl

variable (r) in
/-- The other end at a slot of the second cell of a pair. -/
theorem oppositeEnd_pairList_odd (a : ℕ) :
    oppositeEnd (pairList l r) (2 * a + 1) = 2 * r.opposite a + 1 := by
  rw [oppositeEnd, pairList, List.map_append, List.prod_append, Equiv.Perm.mul_apply,
    prod_apply_eq_self (fs := List.map CellItem.flip (l.map _)) fun f hf => ?_]
  · rw [List.map_map, opposite, oppositeEnd]
    induction r generalizing a with
    | nil => rfl
    | cons x r ih =>
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, Function.comp_apply, ih]
      rw [flip_eq_formPerm, flip_eq_formPerm, show ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl
        Sum.inr Sum.inr Sum.inl : PairItem α β γ).ends = x.ends.map (2 * · + 1) by
          cases x <;> rfl]
      exact formPerm_map_apply (fun a b h => by simpa using h) _ _
  · simp only [List.map_map, List.mem_map, Function.comp_apply] at hf
    obtain ⟨x, -, rfl⟩ := hf
    cases x <;> simp [mapSlots, mapIndex, CellItem.flip]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

variable (r) in
/-- The steps along the circles of the second cell of a pair. -/
theorem iterate_step_pairList (a k : ℕ) :
    (⇑(oppositeEnd (pairList l r) * nextSlot (pairList l r)))^[k] (2 * a + 1) =
      2 * (⇑r.faceStep)^[k] a + 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.Perm.mul_apply,
      nextSlot_pairList_odd, oppositeEnd_pairList_odd, ih]
    rfl

/-- A slot of a surface comes back on its circle within the number of slots. -/
theorem IsNodal.exists_iterate_faceStep (hr : r.IsNodal) {a : ℕ} (ha : a ∈ r.slots) :
    ∃ k < r.slots.length, (⇑r.faceStep)^[k + 1] a = a := by
  have hstep : ∀ x ∈ r.slots, r.faceStep x ∈ r.slots := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hr.exists_end (hr.next_mem_slots hx)
    rw [faceStep, Equiv.Perm.mul_apply, opposite_eq]
    exact hr.end_mem_slots hy
      (prod_formPerm_apply_mem hr.nodup_ends (List.mem_map_of_mem hy) hxy)
  have hmem : ∀ k, (⇑r.faceStep)^[k] a ∈ r.slots := fun k => by
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hcard : r.slots.toFinset.card < (Finset.range (r.slots.length + 1)).card := by
    have := r.slots.toFinset_card_le
    simp only [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun k => (⇑r.faceStep)^[k] a) fun k _ => List.mem_toFinset.2 (hmem k)
  simp only [Finset.mem_range] at hi hj
  wlog h : i < j generalizing i j
  · exact this j i hij.symm e.symm hj hi (by omega)
  refine ⟨j - i - 1, by omega, (r.faceStep.injective.iterate i) ?_⟩
  rw [← Function.iterate_add_apply, e]
  congr 1
  omega

/-- **The corners along a circle of the second cell do not see the first cell.** -/
theorem circleCorners_pairList (hr : r.IsNodal) {a : ℕ} (ha : a ∈ r.slots) :
    circleCorners (pairList l r) (2 * a + 1) =
      circleCorners (pairList ([] : CellList α β) r) (2 * a + 1) := by
  obtain ⟨k, hk, hret⟩ := hr.exists_iterate_faceStep ha
  have hlen : ∀ l : CellList α β,
      r.slots.length ≤ ((pairList l r).flatMap CellItem.word).length := fun l => by
    have e : ∀ x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen),
        ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl :
          PairItem α β γ).word.length = x.word.length := fun x => by
      cases x <;> simp [mapSlots, mapIndex, word]
    simp [pairList, slots, List.flatMap_append, List.length_flatMap, List.map_map,
      Function.comp_def, e]
  unfold circleCorners
  simp only [iterate_step_pairList]
  congr 1
  have key : ∀ n, r.slots.length ≤ n →
      ((List.range n).map fun j => 2 * (⇑r.faceStep)^[j + 1] a + 1).takeWhile
          (fun x => x != 2 * a + 1) =
        ((List.range r.slots.length).map fun j => 2 * (⇑r.faceStep)^[j + 1] a + 1).takeWhile
          (fun x => x != 2 * a + 1) := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [List.range_add, List.map_append, List.takeWhile_append, if_neg fun h => ?_]
    have := List.mem_takeWhile_imp (p := fun x => x != 2 * a + 1)
      (l := (List.range r.slots.length).map fun j => 2 * (⇑r.faceStep)^[j + 1] a + 1)
      (x := 2 * (⇑r.faceStep)^[k + 1] a + 1) (by
        rw [(List.takeWhile_prefix _).eq_of_length h]
        exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    simp [hret] at this
  rw [key _ (hlen l), key _ (hlen [])]

variable (r) in
/-- The corners along a circle of the second cell lie on that circle. -/
theorem exists_of_mem_circleCorners {a x : ℕ}
    (hx : x ∈ circleCorners (pairList l r) (2 * a + 1)) :
    ∃ b, x = 2 * b + 1 ∧ r.faceStep.SameCycle a b := by
  simp only [circleCorners, iterate_step_pairList, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨a, rfl, Equiv.Perm.SameCycle.refl _ _⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ((List.takeWhile_sublist _).subset hx)
    refine ⟨_, rfl, (k + 1 : ℕ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]

variable (r) in
/-- The glued closed boundaries of a pair are those of the second cell. -/
theorem lookup_closedInIndex_pairList (c : Fin β.numClosed) :
    ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) =
      ((r.filterMap CellItem.closedInIndex).lookup c).map (2 * · + 1) := by
  simp only [pairList, List.filterMap_append]
  have hl : ((l.map fun x => ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr :
      PairItem α β γ)).filterMap CellItem.closedInIndex).lookup (Sum.inr c) = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    obtain ⟨y, hy, hyq⟩ := List.mem_filterMap.1 hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    cases x <;> simp [mapSlots, mapIndex, closedInIndex] at hyq
    subst hyq; rfl
  have hr : (r.map fun x => ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl :
      PairItem α β γ)).filterMap CellItem.closedInIndex =
      (r.filterMap CellItem.closedInIndex).map
        (Prod.map (Sum.inr : _ → Fin α.numClosed ⊕ Fin β.numClosed) (2 * · + 1)) := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x <;> rfl
  rw [List.lookup_append, hl, Option.or_none, hr]
  exact lookup_map_of_beq (f := (Sum.inr : _ → Fin α.numClosed ⊕ Fin β.numClosed))
    (fun _ _ => rfl) _ _ _

variable (r) in
/-- The glued closed boundary sits at an incoming slot of the second cell. -/
theorem exists_of_lookup_closedInIndex {c : Fin β.numClosed} {s : ℕ}
    (h : ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) = some s) :
    ∃ a, s = 2 * a + 1 ∧ (c, a) ∈ r.filterMap CellItem.closedInIndex := by
  rw [lookup_closedInIndex_pairList] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 ha
  exact ⟨a, rfl, e ▸ by simp⟩

/-- The slot of an incoming closed boundary of a surface is a slot. -/
theorem IsNodal.closedIn_mem_slots (hr : r.IsNodal) {c : Fin β.numClosed} {a : ℕ}
    (h : (c, a) ∈ r.filterMap CellItem.closedInIndex) : a ∈ r.slots := by
  obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 h
  cases x <;> simp [closedInIndex] at hxc
  obtain ⟨rfl, rfl⟩ := hxc
  exact hr.end_mem_slots hx (by simp [ends])

variable (r) in
/-- A slot of the second cell lies on a component with room in the pair iff it does so in the
second cell alone. -/
theorem any_isStable_pairList (b : ℕ) :
    ((pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = 2 * b + 1) =
      ((pairList ([] : CellList α β) r).any fun y =>
        y.isStable && y.word.any fun z => z.1 = 2 * b + 1) := by
  have hl : ((l.map fun x => ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr :
      PairItem α β γ)).any fun y => y.isStable && y.word.any fun z => z.1 = 2 * b + 1) = false := by
    simp only [List.any_eq_false, List.mem_map, forall_exists_index, and_imp]
    rintro _ x - rfl h
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, z, hz, hzb⟩ := h
    cases x <;> simp [mapSlots, mapIndex, word] at hz
    all_goals
      obtain ⟨p, q, -, rfl⟩ := hz
      simp at hzb
      omega
  rw [pairList, List.any_append, hl, Bool.or_false]
  simp [pairList]

/-- **Gluing a closed boundary sees only the second cell** of the pair that it is read in. -/
theorem glueClosed_pairList (d : ℤ) (hr : r.IsNodal) (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ)) :
    glueClosed d (pairList l r) c t = glueClosed d (pairList ([] : CellList α β) r) c t := by
  cases hl : ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) with
  | none =>
    have hl' := hl
    rw [lookup_closedInIndex_pairList, ← lookup_closedInIndex_pairList ([] : CellList α β)] at hl'
    unfold glueClosed
    simp only [hl, hl']
  | some s =>
    have hl' := hl
    rw [lookup_closedInIndex_pairList, ← lookup_closedInIndex_pairList ([] : CellList α β)] at hl'
    obtain ⟨a, rfl, ha⟩ := exists_of_lookup_closedInIndex l r hl
    have hroom : (circleCorners (pairList ([] : CellList α β) r) (2 * a + 1)).map
        (fun x => (pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = x) =
        (circleCorners (pairList ([] : CellList α β) r) (2 * a + 1)).map fun x =>
          (pairList ([] : CellList α β) r).any fun y =>
            y.isStable && y.word.any fun z => z.1 = x :=
      List.map_congr_left fun x hx => by
        obtain ⟨b, rfl, -⟩ := exists_of_mem_circleCorners _ r hx
        exact any_isStable_pairList l r b
    unfold glueClosed
    simp only [hl, hl']
    split
    · rename_i heq h
      cases heq
      simp only [circleCorners_pairList l hr (hr.closedIn_mem_slots ha), hroom]
    · rfl

/-- **Different glued boundaries have different corners.** -/
theorem eq_of_mem_circleCorners (hr : r.IsNodal) {c c' : Fin β.numClosed} {s s' x : ℕ}
    (hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c) = some s)
    (hs' : ((pairList l r).filterMap CellItem.closedInIndex).lookup (Sum.inr c') = some s')
    (hx : x ∈ circleCorners (pairList l r) s) (hx' : x ∈ circleCorners (pairList l r) s') :
    c = c' := by
  obtain ⟨a, rfl, ha⟩ := exists_of_lookup_closedInIndex l r hs
  obtain ⟨a', rfl, ha'⟩ := exists_of_lookup_closedInIndex l r hs'
  obtain ⟨b, rfl, hab⟩ := exists_of_mem_circleCorners l r hx
  obtain ⟨b', hb, hab'⟩ := exists_of_mem_circleCorners l r hx'
  obtain rfl : b = b' := by omega
  have e := hr.closed_face_unique a (List.mem_map.2 ⟨_, ha, rfl⟩) a'
    (List.mem_map.2 ⟨_, ha', rfl⟩) (hab.trans hab'.symm)
  subst e
  have hnd : ((r.filterMap CellItem.closedInIndex).map Prod.snd).Nodup := by
    have hsub : ∀ g : CellList β γ, ((g.filterMap CellItem.closedInIndex).map Prod.snd).Sublist
        (g.flatMap CellItem.ends) := fun g => by
      induction g with
      | nil => exact List.Sublist.refl _
      | cons y g ih =>
        cases y with
        | closedIn c a =>
          simpa [List.filterMap_cons, closedInIndex, ends] using ih
        | _ => simpa [List.filterMap_cons, closedInIndex] using
            ih.trans (List.sublist_append_right _ _)
    exact (hsub r).nodup (hr.ends_perm.nodup_iff.2 hr.nodup_slots)
  exact congrArg Prod.fst (List.inj_on_of_nodup_map hnd ha ha' rfl)

end CellList

end ChainFactorization
