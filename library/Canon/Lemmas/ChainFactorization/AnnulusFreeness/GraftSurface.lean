/-
Grafting standard annuli onto an open surface gives a surface.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface

/-!
# A grafted surface is a surface

For non-empty words `w`, grafting the standard annuli onto a surface to `cutBoundary β w` with open
incoming boundary gives a surface to `β`: the annuli have the odd slots, the open part the even
ones, and the branes agree along the new edges by the choice of the intervals.

* `ChainFactorization.CellList.IsNodal.graft`: the grafted list is a surface.
* `ChainFactorization.CellList.hasWords_graft`: its circles carry `w`.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L} (w : Fin β.numClosed → List L)

/-- The corners of the words, circle by circle. -/
def corners : List (Σ c : Fin β.numClosed, Fin (w c).length) :=
  (List.finRange β.numClosed).flatMap fun c => (List.finRange (w c).length).map (Sigma.mk c)

/-- The slot of a standard annulus at a corner. -/
abbrev cornerSlot (z : Σ c : Fin β.numClosed, Fin (w c).length) : ℕ :=
  graftSlot (cutSlot β w (.inr z))

theorem mem_corners (z : Σ c : Fin β.numClosed, Fin (w c).length) : z ∈ corners w :=
  List.mem_flatMap.2 ⟨z.1, List.mem_finRange _, List.mem_map.2 ⟨z.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_corners : (corners w).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => (List.nodup_finRange _).map sigma_mk_injective,
    (List.nodup_finRange _).imp fun {c c'} hcc y hy hy' => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
  obtain ⟨k', -, hk⟩ := List.mem_map.1 hy'
  exact hcc (congrArg Sigma.fst hk).symm

theorem cornerSlot_injective : Function.Injective (cornerSlot (β := β) w) := fun a b h =>
  Sum.inr_injective ((cutSlot β w).injective
    (Fin.ext (by simp only [cornerSlot, graftSlot] at h; omega)))

/-- The slots of the standard annuli. -/
theorem slots_graftAnnuli :
    (graftAnnuli (α := α) w).slots = (corners w).map (cornerSlot w) := by
  simp [graftAnnuli, corners, cornerSlot, slots, List.flatMap_map, List.map_flatMap,
    CellItem.word, Function.comp_def]

/-- Grafting keeps the words of the items of the open part, doubled. -/
theorem word_graftItem (x : CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen)
    (Fin (β.numOpen + ∑ c, (w c).length))) :
    (graftItem w x).word = x.word.map (Prod.map (2 * ·) id) := by
  cases x with
  | annulus c v => exact c.elim0
  | openOut j a =>
    simp only [graftItem]
    split <;> rfl
  | _ => rfl

variable {w} {m : CellList α (cutBoundary β w)}

/-- The slots of a grafted list. -/
theorem slots_graft :
    (graft w m).slots = (corners w).map (cornerSlot w) ++ m.slots.map (2 * ·) := by
  rw [graft, slots, List.flatMap_append, List.map_append, ← slots, slots_graftAnnuli]
  congr 1
  simp [slots, List.flatMap_map, List.map_flatMap, word_graftItem, Function.comp_def]

/-- The indices of the outgoing boundaries, sorted into open boundaries and corners. -/
theorem openOut_sorted (hm : m.IsNodal) :
    (((m.filterMap CellItem.openOutIndex).map Prod.fst).map (cutSlot β w).symm).Perm
      ((List.finRange β.numOpen).map Sum.inl ++ (corners w).map Sum.inr) := by
  refine (hm.openOut_perm.map _).trans ((List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (cutSlot β w).symm.injective) (List.nodup_append.2
      ⟨(List.nodup_finRange _).map Sum.inl_injective, (nodup_corners w).map Sum.inr_injective,
        ?_⟩)).2 fun s => ?_)
  · simp
  · constructor
    · intro _
      rcases s with o | z
      · simp
      · simp [mem_corners w z]
    · exact fun _ => List.mem_map.2 ⟨cutSlot β w s, List.mem_finRange _, by simp⟩

/-- The ends of a grafted list: the doubled ones and one at each corner reached. -/
theorem ends_graft (m : CellList α (cutBoundary β w)) :
    ((graft w m).flatMap CellItem.ends).Perm
      ((((m.filterMap CellItem.openOutIndex).map Prod.fst).map (cutSlot β w).symm).filterMap
          (fun s => s.getRight?.map (cornerSlot w)) ++ (m.flatMap CellItem.ends).map (2 * ·)) := by
  have h0 : (graftAnnuli (α := α) w).flatMap CellItem.ends = [] := by
    simp [graftAnnuli, CellItem.ends]
  rw [graft, List.flatMap_append, h0, List.nil_append]
  induction m with
  | nil => exact List.Perm.refl _
  | cons x m ih =>
    cases x with
    | annulus c v => exact c.elim0
    | openOut j a =>
      simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, CellItem.openOutIndex,
        graftItem, List.map_append, CellItem.ends]
      rcases h : (cutSlot β w).symm j with o | z
      · simp only [Sum.getRight?_inl, Option.map_none, List.map_nil,
          List.singleton_append]
        exact (ih.cons _).trans List.perm_middle.symm
      · have hj : graftSlot j = cornerSlot w z := by
          rw [cornerSlot, ← h, Equiv.apply_symm_apply]
        simp only [Sum.getRight?_inr, Option.map_some, List.map_nil,
          List.cons_append, List.nil_append, hj]
        exact ((ih.cons _).trans List.perm_middle.symm).cons _
    | edge a b =>
      simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, CellItem.openOutIndex,
        graftItem, List.map_append, CellItem.ends]
      exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    | _ =>
      simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, CellItem.openOutIndex,
        graftItem, List.map_append, CellItem.ends, List.nil_append]
      first
        | exact ih
        | exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)

/-- The circles of a grafted list carry `w`. -/
theorem hasWords_graft (m : CellList α (cutBoundary β w)) : HasWords w (graft w m) := by
  intro c v h
  rcases List.mem_append.1 h with h | h
  · simp only [graftAnnuli, List.mem_map] at h
    obtain ⟨c', -, e⟩ := h
    cases e
    simp only [List.map_map, Function.comp_def]
    exact List.ext_getElem (by simp) fun i hi hi' => by simp
  · obtain ⟨x, -, e⟩ := List.mem_map.1 h
    cases x with
    | annulus c' v' => exact c'.elim0
    | openOut j a =>
      simp only [graftItem] at e
      split at e <;> exact absurd e (by simp)
    | _ => simp [graftItem] at e

variable (hm : m.IsNodal)
include hm

/-- A grafted surface has no slot twice. -/
theorem nodup_slots_graft : (graft w m).slots.Nodup := by
  rw [slots_graft, List.nodup_append]
  refine ⟨(nodup_corners w).map (cornerSlot_injective w),
    hm.nodup_slots.map fun a b (h : 2 * a = 2 * b) => by omega, fun a ha b hb => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
  simp only [cornerSlot, graftSlot]
  omega

/-- The branes at a slot of a standard annulus. -/
theorem labels_graft_odd (c : Fin β.numClosed) (k : Fin (w c).length) :
    (graft w m).labelAfter (cornerSlot w ⟨c, k⟩) = some ((w c).get k) ∧
      (graft w m).labelBefore (cornerSlot w ⟨c, k⟩) = some ((w c).get (prevCorner k)) := by
  have hn := nodup_slots_graft hm
  have hx : CellItem.annulus c ((List.finRange (w c).length).map fun i =>
      (cornerSlot w ⟨c, i⟩, some ((w c).get i))) ∈ graft w m :=
    List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
  have hz : ∀ i, (cornerSlot w ⟨c, i⟩, some ((w c).get i)) ∈ (List.finRange (w c).length).map
      fun i => (cornerSlot w ⟨c, i⟩, some ((w c).get i)) :=
    fun i => List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  refine ⟨labelAfter_eq hn hx (hz k), ?_⟩
  have e : (graft w m).next (cornerSlot w ⟨c, prevCorner k⟩) = cornerSlot w ⟨c, k⟩ := by
    rw [next_apply_of_mem_word hn hx (List.mem_map_of_mem (hz _))]
    simp only [CellItem.word, List.map_map, Function.comp_def]
    have hnd : ((List.finRange (w c).length).map fun i => cornerSlot w ⟨c, i⟩).Nodup :=
      (List.nodup_finRange _).map fun a b h => eq_of_heq (Sigma.mk.inj (cornerSlot_injective w h)).2
    have := List.formPerm_apply_getElem _ hnd (prevCorner k).val (by simp)
    simpa [prevCorner_add_one] using this
  rw [labelBefore, ← e, Equiv.symm_apply_apply]
  exact labelAfter_eq hn hx (hz _)

/-- The corners of the open part keep their branes. -/
theorem labels_graft_even {a : ℕ} (ha : a ∈ m.slots) :
    (graft w m).labelAfter (2 * a) = m.labelAfter a ∧
      (graft w m).labelBefore (2 * a) = m.labelBefore a := by
  have hn := nodup_slots_graft hm
  have after : ∀ b ∈ m.slots, (graft w m).labelAfter (2 * b) = m.labelAfter b := by
    intro b hb
    obtain ⟨x, hx, hbx⟩ := mem_slots.1 hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hbx
    rw [labelAfter_eq hm.nodup_slots hx (a := z.1) (v := z.2) hz]
    refine labelAfter_eq hn (x := graftItem w x)
      (List.mem_append_right _ (List.mem_map_of_mem hx)) (a := 2 * z.1) (v := z.2) ?_
    rw [word_graftItem]
    exact List.mem_map_of_mem (f := Prod.map (2 * ·) id) hz
  refine ⟨after a ha, ?_⟩
  have hb : m.next.symm a ∈ m.slots := next_symm_mem_of_nodup ha
  obtain ⟨x, hx, hbx⟩ := mem_slots.1 hb
  have hw' : (graftItem w x).word.map Prod.fst = (x.word.map Prod.fst).map (2 * ·) := by
    rw [word_graftItem, List.map_map, List.map_map]
    rfl
  have e : (graft w m).next (2 * m.next.symm a) = 2 * a := by
    rw [next_apply_of_mem_word hn (List.mem_append_right _ (List.mem_map_of_mem hx))
        (hw' ▸ List.mem_map_of_mem hbx), hw',
      formPerm_map_apply (fun p q (h : 2 * p = 2 * q) => by omega),
      ← next_apply_of_mem_word hm.nodup_slots hx hbx, Equiv.apply_symm_apply]
  rw [labelBefore, ← e, Equiv.symm_apply_apply, after _ hb, labelBefore]

/-- **Grafting standard annuli onto a surface gives a surface.** -/
theorem IsNodal.graft (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) :
    (CellList.graft w m).IsNodal := by
  have hK := openOut_sorted hm
  have hnone : ∀ a ∈ (CellList.graft w m).slots, (CellList.graft w m).labelAfter a ≠ none := by
    intro a ha
    rw [slots_graft, List.mem_append, List.mem_map, List.mem_map] at ha
    rcases ha with ⟨⟨c, k⟩, -, rfl⟩ | ⟨b, hb, rfl⟩
    · simp [(labels_graft_odd hm c k).1]
    · rw [(labels_graft_even hm hb).1]
      exact hm.labelAfter_ne_none hα hb
  have hend : ∀ (x : CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen)
      (Fin (cutBoundary β w).numOpen)), x ∈ m → ∀ a ∈ x.ends,
      (CellList.graft w m).labelAfter (2 * a) = m.labelAfter a ∧
        (CellList.graft w m).labelBefore (2 * a) = m.labelBefore a :=
    fun x hx a ha => labels_graft_even hm (hm.end_mem_slots hx ha)
  have hmem : ∀ y, y ∈ CellList.graft w m → y ∈ graftAnnuli (α := α) w ∨
      ∃ x ∈ m, graftItem w x = y := fun y hy =>
    (List.mem_append.1 hy).imp id fun h => List.mem_map.1 h
  exact ⟨nodup_slots_graft hm, by
      refine (ends_graft m).trans ?_
      rw [slots_graft]
      refine List.Perm.append ((hK.filterMap _).trans (List.Perm.of_eq ?_)) (hm.ends_perm.map _)
      simp [List.filterMap_append, List.filterMap_map, Function.comp_def], by
      refine List.Perm.of_eq ?_
      rw [CellList.graft, List.filterMap_append, List.filterMap_map]
      have h0 : m.filterMap (CellItem.annulusIndex ∘ graftItem (α := α) w) = [] :=
        List.filterMap_eq_nil_iff.2 fun x _ => by
          cases x with
          | annulus c v => exact c.elim0
          | openOut j a => simp only [Function.comp_apply, graftItem]; split <;> rfl
          | _ => rfl
      rw [h0, List.append_nil]
      simp [graftAnnuli, List.filterMap_map, Function.comp_def, CellItem.annulusIndex], by
      rw [List.eq_nil_iff_forall_not_mem.2
          (fun c => (Fin.cast hα c).elim0 : ∀ c, c ∉ List.finRange α.numClosed),
        List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
          ∀ c, c ∉ ((CellList.graft w m).filterMap CellItem.closedInIndex).map Prod.fst)], by
      refine (List.Perm.of_eq ?_).trans hm.openIn_perm
      rw [CellList.graft, List.filterMap_append, List.map_append, List.filterMap_map,
        List.map_filterMap, List.map_filterMap, List.map_filterMap,
        List.filterMap_eq_nil_iff.2 fun x hx => ?_, List.nil_append]
      · refine List.filterMap_congr fun x _ => ?_
        cases x with
        | annulus c v => exact c.elim0
        | openOut j a => simp only [Function.comp_apply, graftItem]; split <;> rfl
        | _ => rfl
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        rfl, by
      have h₁ : ((CellList.graft w m).filterMap CellItem.openOutIndex).map Prod.fst =
          (((m.filterMap CellItem.openOutIndex).map Prod.fst).map (cutSlot β w).symm).filterMap
            Sum.getLeft? := by
        rw [CellList.graft, List.filterMap_append, List.map_append, List.filterMap_map,
          List.map_filterMap, List.map_filterMap, List.map_filterMap, List.map_filterMap,
          List.filterMap_filterMap, List.filterMap_eq_nil_iff.2 fun x hx => ?_, List.nil_append]
        · refine List.filterMap_congr fun x _ => ?_
          cases x with
          | annulus c v => exact c.elim0
          | openOut j a =>
            simp only [Function.comp_apply, graftItem, CellItem.openOutIndex, Option.map_some,
              Option.bind_some]
            rcases (cutSlot β w).symm j with o | z <;> rfl
          | _ => rfl
        · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
          rfl
      rw [h₁]
      refine (hK.filterMap _).trans (List.Perm.of_eq ?_)
      simp [List.filterMap_append, List.filterMap_map, Function.comp_def], fun v hv => by
      rcases hmem _ hv with h | ⟨x, hx, e⟩
      · simp [graftAnnuli] at h
      · cases x with
        | annulus c u => exact c.elim0
        | openOut j a => simp only [graftItem] at e; split at e <;> exact absurd e (by simp)
        | disc u =>
          obtain rfl : u.map (Prod.map (2 * ·) id) = v := by simpa [graftItem] using e
          simpa using hm.disc_ne_nil _ hx
        | _ => simp [graftItem] at e, fun c v hv e => by
      have := hasWords_graft m c v hv
      rw [e, List.map_nil] at this
      exact hne c (List.map_eq_nil_iff.1 this.symm), fun a b h => by
      rcases hmem _ h with h | ⟨x, hx, e⟩
      · simp [graftAnnuli] at h
      · cases x with
        | annulus c u => exact c.elim0
        | edge p q =>
          obtain ⟨rfl, rfl⟩ : 2 * p = a ∧ 2 * q = b := by simpa [graftItem] using e
          rw [(hend _ hx p (by simp [CellItem.ends])).1, (hend _ hx p (by simp [CellItem.ends])).2,
            (hend _ hx q (by simp [CellItem.ends])).1, (hend _ hx q (by simp [CellItem.ends])).2]
          exact hm.edge_labels p q hx
        | openOut j p =>
          simp only [graftItem] at e
          rcases hs : (cutSlot β w).symm j with o | ⟨c, k⟩ <;> rw [hs] at e
          · simp at e
          · obtain ⟨rfl, rfl⟩ : graftSlot j = a ∧ 2 * p = b := by simpa using e
            have hj : graftSlot j = cornerSlot w ⟨c, k⟩ := by
              rw [cornerSlot, ← hs, Equiv.apply_symm_apply]
            rw [hj, (hend _ hx p (by simp [CellItem.ends])).1,
              (hend _ hx p (by simp [CellItem.ends])).2, (labels_graft_odd hm c k).1,
              (labels_graft_odd hm c k).2, (hm.openOut_labels j p hx).1,
              (hm.openOut_labels j p hx).2]
            simp [hs]
        | _ => simp [graftItem] at e, fun o a h => by
      rcases hmem _ h with h | ⟨x, hx, e⟩
      · simp [graftAnnuli] at h
      · cases x with
        | annulus c u => exact c.elim0
        | openOut j p => simp only [graftItem] at e; split at e <;> exact absurd e (by simp)
        | openIn o' p =>
          obtain ⟨rfl, rfl⟩ : o' = o ∧ 2 * p = a := by simpa [graftItem] using e
          rw [(hend _ hx p (by simp [CellItem.ends])).1, (hend _ hx p (by simp [CellItem.ends])).2]
          exact hm.openIn_labels o' p hx
        | _ => simp [graftItem] at e, fun o a h => by
      rcases hmem _ h with h | ⟨x, hx, e⟩
      · simp [graftAnnuli] at h
      · cases x with
        | annulus c u => exact c.elim0
        | openOut j p =>
          simp only [graftItem] at e
          rcases hs : (cutSlot β w).symm j with o' | z <;> rw [hs] at e
          · obtain ⟨rfl, rfl⟩ : o' = o ∧ 2 * p = a := by simpa using e
            rw [(hend _ hx p (by simp [CellItem.ends])).1, 
              (hend _ hx p (by simp [CellItem.ends])).2,
              (hm.openOut_labels j p hx).1, (hm.openOut_labels j p hx).2]
            simp [hs]
          · simp at e
        | _ => simp [graftItem] at e, fun c => (Fin.cast hα c).elim0,
    fun a ha h => absurd h (hnone a ha), fun a ha => by
      obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
      exact (Fin.cast hα c).elim0⟩

end ChainFactorization.CellList
