import Canon.Lemmas.ChainFactorization.CellularUnion.Surface

/-!
# A union is a surface exactly when its summands are

## Main statements

* `ChainFactorization.CellList.IsNodal.disjointUnion`: a disjoint union of two surfaces is one.
* `ChainFactorization.CellList.IsNodal.of_disjointUnion_left`, `of_disjointUnion_right`: its
  summands are surfaces.
-/

universe u

namespace ChainFactorization

namespace CellList

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} (l : CellList α β) (r : CellList α' β')

theorem nodup_slots_disjointUnion :
    (l.disjointUnion r).slots.Nodup ↔ l.slots.Nodup ∧ r.slots.Nodup := by
  rw [slots_disjointUnion, List.nodup_append, List.nodup_map_iff two_mul_injective,
    List.nodup_map_iff two_mul_add_one_injective]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  simp only [List.mem_map]
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
  omega

theorem ends_perm_disjointUnion :
    ((l.disjointUnion r).flatMap CellItem.ends).Perm (l.disjointUnion r).slots ↔
      (l.flatMap CellItem.ends).Perm l.slots ∧ (r.flatMap CellItem.ends).Perm r.slots := by
  rw [flatMap_ends_disjointUnion, slots_disjointUnion]
  exact perm_slots_iff _ _ _ _

theorem faceStep_left : PermIntertwines (2 * ·) l.faceStep (l.disjointUnion r).faceStep :=
  (intertwines_opposite_left l r).mul (intertwines_next_left l r)

theorem faceStep_right : PermIntertwines (2 * · + 1) r.faceStep (l.disjointUnion r).faceStep :=
  (intertwines_opposite_right l r).mul (intertwines_next_right l r)

theorem closed_face_disjointUnion :
    (∀ a ∈ (l.disjointUnion r).slots, (l.disjointUnion r).labelAfter a = none →
      ∃ b ∈ (l.disjointUnion r).closedInSlots, (l.disjointUnion r).faceStep.SameCycle a b) ↔
    (∀ a ∈ l.slots, l.labelAfter a = none →
      ∃ b ∈ l.closedInSlots, l.faceStep.SameCycle a b) ∧
    ∀ a ∈ r.slots, r.labelAfter a = none →
      ∃ b ∈ r.closedInSlots, r.faceStep.SameCycle a b := by
  rw [slots_disjointUnion, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
  simp only [labelAfter_left, labelAfter_right, closedInSlots_disjointUnion, List.mem_append,
    List.mem_map]
  refine and_congr (forall₂_congr fun a _ => imp_congr_right fun _ => ⟨?_, ?_⟩)
    (forall₂_congr fun a _ => imp_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨_, hb | hb, hc⟩
    · obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨b, hb, ((faceStep_left l r).sameCycle_iff two_mul_injective).1 hc⟩
    · obtain ⟨b, -, rfl⟩ := hb
      obtain ⟨c, hc⟩ := (faceStep_left l r).exists_eq_of_sameCycle hc
      omega
  · rintro ⟨b, hb, hc⟩
    exact ⟨_, Or.inl ⟨b, hb, rfl⟩, ((faceStep_left l r).sameCycle_iff two_mul_injective).2 hc⟩
  · rintro ⟨_, hb | hb, hc⟩
    · obtain ⟨b, -, rfl⟩ := hb
      obtain ⟨c, hc⟩ := (faceStep_right l r).exists_eq_of_sameCycle hc
      omega
    · obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨b, hb, ((faceStep_right l r).sameCycle_iff two_mul_add_one_injective).1 hc⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨_, Or.inr ⟨b, hb, rfl⟩,
      ((faceStep_right l r).sameCycle_iff two_mul_add_one_injective).2 hc⟩

theorem closed_face_unique_disjointUnion :
    (∀ a ∈ (l.disjointUnion r).closedInSlots, ∀ b ∈ (l.disjointUnion r).closedInSlots,
      (l.disjointUnion r).faceStep.SameCycle a b → a = b) ↔
    (∀ a ∈ l.closedInSlots, ∀ b ∈ l.closedInSlots, l.faceStep.SameCycle a b → a = b) ∧
    ∀ a ∈ r.closedInSlots, ∀ b ∈ r.closedInSlots, r.faceStep.SameCycle a b → a = b := by
  simp only [closedInSlots_disjointUnion, List.forall_mem_append, List.forall_mem_map]
  have hl := faceStep_left l r
  have hr := faceStep_right l r
  constructor
  · exact fun h => ⟨fun a ha b hb hc =>
      two_mul_injective ((h.1 a ha).1 b hb ((hl.sameCycle_iff two_mul_injective).2 hc)),
      fun a ha b hb hc => two_mul_add_one_injective
        ((h.2 a ha).2 b hb ((hr.sameCycle_iff two_mul_add_one_injective).2 hc))⟩
  · refine fun h => ⟨fun a ha => ⟨fun b hb hc => ?_, fun b _ hc => ?_⟩,
      fun a ha => ⟨fun b _ hc => ?_, fun b hb hc => ?_⟩⟩
    · exact congrArg _ (h.1 a ha b hb ((hl.sameCycle_iff two_mul_injective).1 hc))
    · obtain ⟨c, hc⟩ := hl.exists_eq_of_sameCycle hc
      omega
    · obtain ⟨c, hc⟩ := hr.exists_eq_of_sameCycle hc
      omega
    · exact congrArg (2 * · + 1)
        (h.2 a ha b hb ((hr.sameCycle_iff two_mul_add_one_injective).1 hc))

theorem annulus_perm_disjointUnion :
    ((l.disjointUnion r).filterMap CellItem.annulusIndex).Perm
        (List.finRange (β.union β').numClosed) ↔
      (l.filterMap CellItem.annulusIndex).Perm (List.finRange β.numClosed) ∧
      (r.filterMap CellItem.annulusIndex).Perm (List.finRange β'.numClosed) := by
  rw [annulusIndex_disjointUnion]
  exact perm_finRange_iff _ _

theorem closedIn_perm_disjointUnion :
    (((l.disjointUnion r).filterMap CellItem.closedInIndex).map Prod.fst).Perm
        (List.finRange (α.union α').numClosed) ↔
      ((l.filterMap CellItem.closedInIndex).map Prod.fst).Perm (List.finRange α.numClosed) ∧
      ((r.filterMap CellItem.closedInIndex).map Prod.fst).Perm (List.finRange α'.numClosed) := by
  rw [closedInIndex_disjointUnion]
  erw [List.map_append, List.map_map, List.map_map]
  refine Iff.trans ?_ (perm_finRange_iff _ _)
  rw [List.map_map, List.map_map]
  rfl

theorem openIn_perm_disjointUnion :
    (((l.disjointUnion r).filterMap CellItem.openInIndex).map Prod.fst).Perm
        (List.finRange (α.union α').numOpen) ↔
      ((l.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α.numOpen) ∧
      ((r.filterMap CellItem.openInIndex).map Prod.fst).Perm (List.finRange α'.numOpen) := by
  rw [openInIndex_disjointUnion]
  erw [List.map_append, List.map_map, List.map_map]
  refine Iff.trans ?_ (perm_finRange_iff _ _)
  rw [List.map_map, List.map_map]
  rfl

theorem openOut_perm_disjointUnion :
    (((l.disjointUnion r).filterMap CellItem.openOutIndex).map Prod.fst).Perm
        (List.finRange (β.union β').numOpen) ↔
      ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen) ∧
      ((r.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β'.numOpen) := by
  rw [openOutIndex_disjointUnion]
  erw [List.map_append, List.map_map, List.map_map]
  refine Iff.trans ?_ (perm_finRange_iff _ _)
  rw [List.map_map, List.map_map]
  rfl

/-- The disjoint union of two surfaces is a surface. -/
theorem IsNodal.disjointUnion {l : CellList α β} {r : CellList α' β'} (hl : l.IsNodal)
    (hr : r.IsNodal) : (l.disjointUnion r).IsNodal :=
  ⟨(nodup_slots_disjointUnion l r).2 ⟨hl.nodup_slots, hr.nodup_slots⟩,
    (ends_perm_disjointUnion l r).2 ⟨hl.ends_perm, hr.ends_perm⟩,
    (annulus_perm_disjointUnion l r).2 ⟨hl.annulus_perm, hr.annulus_perm⟩,
    (closedIn_perm_disjointUnion l r).2 ⟨hl.closedIn_perm, hr.closedIn_perm⟩,
    (openIn_perm_disjointUnion l r).2 ⟨hl.openIn_perm, hr.openIn_perm⟩,
    (openOut_perm_disjointUnion l r).2 ⟨hl.openOut_perm, hr.openOut_perm⟩, by
    intro w hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simpa using hl.disc_ne_nil _ hx
    · simpa using hr.disc_ne_nil _ hx, by
    intro c w hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simpa using hl.annulus_ne_nil _ _ hx
    · simpa using hr.annulus_ne_nil _ _ hx, by
    intro a b hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simpa only [labelAfter_left, labelBefore_left] using hl.edge_labels _ _ hx
    · simpa only [labelAfter_right, labelBefore_right] using hr.edge_labels _ _ hx, by
    intro o a hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simp only [labelAfter_left, labelBefore_left]
      simpa [OpenClosedBoundary.union, Fin.append_left] using hl.openIn_labels _ _ hx
    · simp only [labelAfter_right, labelBefore_right]
      simpa [OpenClosedBoundary.union, Fin.append_right] using hr.openIn_labels _ _ hx, by
    intro o a hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simp only [labelAfter_left, labelBefore_left]
      simpa [OpenClosedBoundary.union, Fin.append_left] using hl.openOut_labels _ _ hx
    · simp only [labelAfter_right, labelBefore_right]
      simpa [OpenClosedBoundary.union, Fin.append_right] using hr.openOut_labels _ _ hx, by
    intro c a hw
    rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ <;> cases x <;> cases e
    · simpa only [labelAfter_left, labelBefore_left] using hl.closedIn_labels _ _ hx
    · simpa only [labelAfter_right, labelBefore_right] using hr.closedIn_labels _ _ hx,
    (closed_face_disjointUnion l r).2 ⟨hl.closed_face, hr.closed_face⟩,
    (closed_face_unique_disjointUnion l r).2 ⟨hl.closed_face_unique, hr.closed_face_unique⟩⟩

variable {l r}

/-- The first summand of a surface is a surface. -/
theorem IsNodal.of_disjointUnion_left (h : (l.disjointUnion r).IsNodal) : l.IsNodal := by
  have hm : ∀ x ∈ l, leftItem α β α' β' x ∈ l.disjointUnion r := fun x hx => by
    rw [disjointUnion_eq]
    exact List.mem_append_left _ (List.mem_map_of_mem hx)
  exact ⟨((nodup_slots_disjointUnion l r).1 h.nodup_slots).1,
    ((ends_perm_disjointUnion l r).1 h.ends_perm).1,
    ((annulus_perm_disjointUnion l r).1 h.annulus_perm).1,
    ((closedIn_perm_disjointUnion l r).1 h.closedIn_perm).1,
    ((openIn_perm_disjointUnion l r).1 h.openIn_perm).1,
    ((openOut_perm_disjointUnion l r).1 h.openOut_perm).1,
    fun w hw e => h.disc_ne_nil _ (hm _ hw) (by rw [e]; rfl),
    fun c w hw e => h.annulus_ne_nil _ _ (hm _ hw) (by rw [e]; rfl), fun a b hw => by
      simpa only [labelAfter_left, labelBefore_left] using h.edge_labels _ _ (hm _ hw),
    fun o a hw => by
      have h' := h.openIn_labels _ _ (hm _ hw)
      simp only [labelAfter_left, labelBefore_left] at h'
      simpa [OpenClosedBoundary.union, Fin.append_left] using h', fun o a hw => by
      have h' := h.openOut_labels _ _ (hm _ hw)
      simp only [labelAfter_left, labelBefore_left] at h'
      simpa [OpenClosedBoundary.union, Fin.append_left] using h', fun c a hw => by
      simpa only [labelAfter_left, labelBefore_left] using h.closedIn_labels _ _ (hm _ hw),
    ((closed_face_disjointUnion l r).1 h.closed_face).1,
    ((closed_face_unique_disjointUnion l r).1 h.closed_face_unique).1⟩

/-- The second summand of a surface is a surface. -/
theorem IsNodal.of_disjointUnion_right (h : (l.disjointUnion r).IsNodal) : r.IsNodal := by
  have hm : ∀ x ∈ r, rightItem α β α' β' x ∈ l.disjointUnion r := fun x hx => by
    rw [disjointUnion_eq]
    exact List.mem_append_right _ (List.mem_map_of_mem hx)
  exact ⟨((nodup_slots_disjointUnion l r).1 h.nodup_slots).2,
    ((ends_perm_disjointUnion l r).1 h.ends_perm).2,
    ((annulus_perm_disjointUnion l r).1 h.annulus_perm).2,
    ((closedIn_perm_disjointUnion l r).1 h.closedIn_perm).2,
    ((openIn_perm_disjointUnion l r).1 h.openIn_perm).2,
    ((openOut_perm_disjointUnion l r).1 h.openOut_perm).2,
    fun w hw e => h.disc_ne_nil _ (hm _ hw) (by rw [e]; rfl),
    fun c w hw e => h.annulus_ne_nil _ _ (hm _ hw) (by rw [e]; rfl), fun a b hw => by
      simpa only [labelAfter_right, labelBefore_right] using h.edge_labels _ _ (hm _ hw),
    fun o a hw => by
      have h' := h.openIn_labels _ _ (hm _ hw)
      simp only [labelAfter_right, labelBefore_right] at h'
      simpa [OpenClosedBoundary.union, Fin.append_right] using h', fun o a hw => by
      have h' := h.openOut_labels _ _ (hm _ hw)
      simp only [labelAfter_right, labelBefore_right] at h'
      simpa [OpenClosedBoundary.union, Fin.append_right] using h', fun c a hw => by
      simpa only [labelAfter_right, labelBefore_right] using h.closedIn_labels _ _ (hm _ hw),
    ((closed_face_disjointUnion l r).1 h.closed_face).2,
    ((closed_face_unique_disjointUnion l r).1 h.closed_face_unique).2⟩

end CellList

end ChainFactorization
