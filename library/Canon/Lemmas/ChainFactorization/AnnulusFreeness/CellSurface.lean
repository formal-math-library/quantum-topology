/-
Generators, units and merges are surfaces.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutSurface
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Targets
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface

/-!
# Cells made of boundaries, components and strips

A list without edges and without incoming closed boundaries is a surface as soon as every slot has
one boundary, every boundary occurs once and the corners at each boundary carry its branes.  This
gives the generators, units and merges of the annulus bimodule as cells.

* `ChainFactorization.CellList.isNodal_append_strips`: the criterion.
* `ChainFactorization.CellList.isNodal_genCell`: the generator is a surface.
* `ChainFactorization.CellList.isNodal_unitCell`: the unit is a surface.
* `ChainFactorization.CellList.isNodal_mergeCell`: the merge is a surface.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {β γ : OpenClosedBoundary L}

/-- The corners `z`, `z'` follow each other cyclically on an item of the list. -/
def IsTurn (l : CellList β γ) (z z' : ℕ × Option L) : Prop :=
  ∃ x ∈ l, z ∈ x.word ∧ z' ∈ x.word ∧ [z.1, z'.1] <:+: x.word.map Prod.fst ++ x.word.map Prod.fst

/-- The branes before and after a slot are read off the turn into it. -/
theorem IsTurn.labels {l : CellList β γ} {z z' : ℕ × Option L} (h : IsTurn l z z')
    (hn : l.slots.Nodup) : l.labelBefore z'.1 = z.2 ∧ l.labelAfter z'.1 = z'.2 := by
  obtain ⟨x, hx, hz, hz', hi⟩ := h
  have hw : (x.word.map Prod.fst).Nodup := by
    rw [slots_eq_flatten, List.nodup_flatten] at hn
    exact hn.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  refine ⟨?_, labelAfter_eq hn hx hz'⟩
  have e : l.next z.1 = z'.1 := by
    rw [next_apply_of_mem_word hn hx (List.mem_map_of_mem hz), formPerm_eq_of_infix hw hi]
  rw [← e, labelBefore_next, labelAfter_eq hn hx hz]

/-- **Criterion**: components and boundaries beside strips form a surface. -/
theorem isNodal_append_strips (hβ : β.numClosed = 0) {X : CellList β γ}
    {S : List (Strip β γ)}
    (hn : (X.slots ++ S.flatMap fun z => [z.2.2.1, z.2.2.2]).Nodup)
    (hends : (X.flatMap CellItem.ends).Perm X.slots)
    (hann : (X.filterMap CellItem.annulusIndex).Perm (List.finRange γ.numClosed))
    (hin : ((X.filterMap CellItem.openInIndex).map Prod.fst ++ S.map (·.1)).Perm
      (List.finRange β.numOpen))
    (hout : ((X.filterMap CellItem.openOutIndex).map Prod.fst ++ S.map (·.2.1)).Perm
      (List.finRange γ.numOpen))
    (hdisc : ∀ v, CellItem.disc v ∈ X → v ≠ [])
    (hannv : ∀ c v, CellItem.annulus c v ∈ X → v ≠ [])
    (hedge : ∀ a b, CellItem.edge a b ∉ X)
    (hsome : ∀ z ∈ X.flatMap CellItem.word, z.2 ≠ none)
    (hXin : ∀ o a, CellItem.openIn o a ∈ X →
      ∃ z, IsTurn X (z, some (β.src o)) (a, some (β.tgt o)))
    (hXout : ∀ o a, CellItem.openOut o a ∈ X →
      ∃ z, IsTurn X (z, some (γ.tgt o)) (a, some (γ.src o)))
    (hS : ∀ z ∈ S, β.src z.1 = γ.src z.2.1 ∧ β.tgt z.1 = γ.tgt z.2.1) :
    IsNodal (X ++ S.flatMap stripItems) := by
  set l := X ++ S.flatMap stripItems with hl
  have hslots : l.slots = X.slots ++ S.flatMap fun z => [z.2.2.1, z.2.2.2] := by
    simp [hl, slots, stripItems, List.flatMap_assoc, List.map_flatMap, CellItem.word]
  have hln : l.slots.Nodup := hslots ▸ hn
  have hturn : ∀ {z z'}, IsTurn X z z' → IsTurn l z z' := fun ⟨x, hx, h⟩ =>
    ⟨x, List.mem_append_left _ hx, h⟩
  have hsome' : ∀ z ∈ l.flatMap CellItem.word, z.2 ≠ none := by
    intro z hz
    rw [hl, List.flatMap_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact hsome z hz
    · obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
      obtain ⟨⟨i, o, p, q⟩, -, hyt⟩ := List.mem_flatMap.1 hy
      simp only [stripItems, List.mem_cons, List.not_mem_nil, or_false] at hyt
      rcases hyt with rfl | rfl | rfl <;> simp [CellItem.word] at hzy
      rcases hzy with rfl | rfl <;> simp
  have hnone : ∀ a ∈ l.slots, l.labelAfter a ≠ none := fun a ha => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
    rw [labelAfter_eq hln hx hzx]
    exact hsome' z hz
  exact ⟨hln, by
      rw [hslots, hl, List.flatMap_append]
      refine hends.append (List.Perm.of_eq ?_)
      simp [stripItems, List.flatMap_assoc, CellItem.ends], by
      simpa [hl, stripItems, List.filterMap_flatMap, CellItem.annulusIndex, List.filterMap_cons,
        List.flatMap_eq_nil_iff.2] using hann, by
      rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hβ c).elim0 :
          ∀ c, c ∉ List.finRange β.numClosed),
        List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hβ c).elim0 :
          ∀ c, c ∉ (l.filterMap CellItem.closedInIndex).map Prod.fst)], by
      refine (List.Perm.of_eq ?_).trans hin
      simp [hl, stripItems, List.filterMap_flatMap, CellItem.openInIndex, List.filterMap_cons,
        ← List.map_eq_flatMap], by
      refine (List.Perm.of_eq ?_).trans hout
      simp [hl, stripItems, List.filterMap_flatMap, CellItem.openOutIndex, List.filterMap_cons,
        ← List.map_eq_flatMap], fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hdisc v hv
      · simp [stripItems] at hv
        obtain ⟨i, o, p, q, -, rfl⟩ := hv
        simp, fun c v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hannv c v hv
      · simp [stripItems] at hv, fun a b h => by
      rcases List.mem_append.1 h with h | h
      · exact absurd h (hedge a b)
      · simp [stripItems] at h, fun o a h => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨z, hz⟩ := hXin o a h
        exact (hturn hz).labels hln
      · simp [stripItems] at h
        obtain ⟨o', p, hz⟩ := h
        obtain ⟨hs, ht⟩ := hS _ hz
        have := IsTurn.labels (z := (p, some (γ.src o'))) (z' := (a, some (γ.tgt o')))
          ⟨.disc [(p, some (γ.src o')), (a, some (γ.tgt o'))], List.mem_append_right _
            (List.mem_flatMap.2 ⟨_, hz, by simp [stripItems]⟩),
            by simp [CellItem.word], by simp [CellItem.word],
            ⟨[], [p, a], by simp [CellItem.word]⟩⟩ hln
        simpa [hs, ht] using this, fun o a h => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨z, hz⟩ := hXout o a h
        exact (hturn hz).labels hln
      · simp [stripItems] at h
        obtain ⟨i, q, hz⟩ := h
        exact IsTurn.labels (z := (q, some (γ.tgt o))) (z' := (a, some (γ.src o)))
          ⟨.disc [(a, some (γ.src o)), (q, some (γ.tgt o))], List.mem_append_right _
            (List.mem_flatMap.2 ⟨_, hz, by simp [stripItems]⟩),
            by simp [CellItem.word], by simp [CellItem.word],
            ⟨[a], [q], by simp [CellItem.word]⟩⟩ hln, fun c => (Fin.cast hβ c).elim0,
    fun a ha h => absurd h (hnone a ha), fun a ha => by
      obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
      exact (Fin.cast hβ c).elim0⟩

/-- Strips have degree zero. -/
theorem degree_append_strips (d : ℤ) (X : CellList β γ) (S : List (Strip β γ)) :
    degree (X ++ S.flatMap stripItems) d = X.degree d := by
  simp [degree, stripItems, List.flatMap_def, List.sum_flatten,
    CellItem.degree, CellItem.cellDim, CellItem.detCount, Function.comp_def]

section Unit

variable {T : OpenClosedBoundary L} (j : Fin T.numOpen)

/-- The intervals other than `j` and `j` itself are all intervals. -/
theorem perm_cons_dropSlot :
    (j :: (List.finRange (T.numOpen - 1)).map (dropSlot j)).Perm (List.finRange T.numOpen) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun i => ?_
  · refine List.nodup_cons.2 ⟨fun h => ?_, (List.nodup_finRange _).map (dropSlot_injective j)⟩
    obtain ⟨i, -, e⟩ := List.mem_map.1 h
    exact dropSlot_ne j i e
  · refine iff_of_true ?_ (List.mem_finRange i)
    by_cases h : i = j
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (List.mem_map.2 ⟨undropSlot j i h, List.mem_finRange _, dropSlot_undropSlot _ _ _⟩)

/-- **The unit is a surface** when the interval has the same brane at both ends. -/
theorem isNodal_unitCell (hT : T.numClosed = 0) (hj : T.src j = T.tgt j) :
    (unitCell T j).IsNodal := by
  refine isNodal_append_strips rfl ?_ (List.Perm.of_eq rfl) ?_ ?_ ?_ (by simp) (by simp)
    (by simp) (by simp [CellItem.word]) (by simp) ?_ (by simp [unitStrips])
  · simp only [slots, List.flatMap_cons, List.flatMap_nil, CellItem.word, List.append_nil,
      List.map_cons, List.map_nil, unitStrips, List.flatMap_map, List.singleton_append]
    refine List.nodup_cons.2 ⟨by simp, List.nodup_flatMap.2 ⟨fun i _ => by simp, ?_⟩⟩
    refine (List.nodup_finRange _).imp fun {a b} h x hx hx' => ?_
    have := Fin.val_ne_of_ne h
    simp at hx hx'
    omega
  · rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hT c).elim0 :
      ∀ c, c ∉ List.finRange T.numClosed)]
    simp [CellItem.annulusIndex, List.filterMap_cons]
  · simp [CellItem.openInIndex, List.filterMap_cons, unitStrips, Function.comp_def]
  · simpa [CellItem.openOutIndex, List.filterMap_cons, unitStrips, Function.comp_def] using
      perm_cons_dropSlot j
  · intro o a h
    obtain ⟨rfl, rfl⟩ : o = j ∧ a = 0 := by simpa using h
    exact ⟨0, .disc [(0, some (T.src o))], by simp, by simp [CellItem.word, hj],
      by simp [CellItem.word], by simp [CellItem.word]⟩

/-- The unit has degree zero. -/
theorem degree_unitCell (d : ℤ) : (unitCell T j).degree d = 0 := by
  rw [unitCell, degree_append_strips]
  simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

variable (m : Fin T.numOpen) (h : m ≠ j)

/-- The outgoing intervals of the strips beside a merge and that of the merge are all. -/
theorem perm_cons_undropSlot :
    (undropSlot j m h ::
      (List.finRange (T.numOpen - 1)).filter fun o => decide (o ≠ undropSlot j m h)).Perm
      (List.finRange (T.numOpen - 1)) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun i => ?_
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).filter _⟩
  · refine iff_of_true ?_ (List.mem_finRange i)
    by_cases hi : i = undropSlot j m h
    · exact hi ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp [hi])

/-- **The merge is a surface** when `m` starts at the brane of `j`. -/
theorem isNodal_mergeCell (hT : T.numClosed = 0) (hj : T.src j = T.tgt j)
    (hm : T.src m = T.tgt j) : (mergeCell T j m h).IsNodal := by
  refine isNodal_append_strips hT ?_ (List.Perm.of_eq (by simp [CellItem.ends, slots,
      CellItem.word])) (by simp [CellItem.annulusIndex, List.filterMap_cons]) ?_ ?_ (by simp)
    (by simp) (by simp) (by simp [CellItem.word]) ?_ ?_ (by simp [mergeStrips])
  · simp only [slots, List.flatMap_cons, List.flatMap_nil, CellItem.word, List.append_nil,
      List.map_cons, List.map_nil, mergeStrips, List.flatMap_map, List.cons_append,
      List.nil_append]
    refine List.nodup_cons.2 ⟨by simp, List.nodup_cons.2 ⟨by simp, List.nodup_cons.2 ⟨by simp,
      List.nodup_flatMap.2 ⟨fun i _ => by simp, ?_⟩⟩⟩⟩
    refine ((List.nodup_finRange _).filter _).imp fun {a b} hab x hx hx' => ?_
    have := Fin.val_ne_of_ne hab
    simp at hx hx'
    omega
  · have e := ((perm_cons_undropSlot j m h).map (dropSlot j)).cons j |>.trans (perm_cons_dropSlot j)
    simpa [CellItem.openInIndex, List.filterMap_cons, mergeStrips, Function.comp_def,
      dropSlot_undropSlot] using e
  · simpa [CellItem.openOutIndex, List.filterMap_cons, mergeStrips, Function.comp_def] using
      perm_cons_undropSlot j m h
  · intro o a ha
    simp at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, _, List.mem_cons_self, by simp [CellItem.word], by simp [CellItem.word],
        ⟨[], [2, 0, 1, 2], by simp [CellItem.word]⟩⟩
    · exact ⟨1, _, List.mem_cons_self, by simp [CellItem.word, hm], by simp [CellItem.word],
        ⟨[0], [0, 1, 2], by simp [CellItem.word]⟩⟩
  · intro o a ha
    obtain ⟨rfl, rfl⟩ : o = undropSlot j m h ∧ a = 0 := by simpa using ha
    exact ⟨2, _, List.mem_cons_self, by simp [CellItem.word, dropSlot_undropSlot],
      by simp [CellItem.word, dropSlot_undropSlot, hm, hj],
      ⟨[0, 1], [1, 2], by simp [CellItem.word]⟩⟩

/-- The merge has degree zero. -/
theorem degree_mergeCell (d : ℤ) : (mergeCell T j m h).degree d = 0 := by
  rw [mergeCell, degree_append_strips]
  simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

end Unit

section Generator

variable (w : Fin β.numClosed → List L)

/-- The slots of the annuli of a generator are the numbers of the intervals of the corners. -/
theorem slots_genAnnuli : (genAnnuli w).slots =
    ((List.finRange β.numClosed).flatMap fun c => (List.finRange (w c).length).map fun k =>
      (cutSlot β w (.inr ⟨c, k⟩)).val) := by
  simp [genAnnuli, slots, List.flatMap_map, List.flatMap_assoc, CellItem.word, List.map_flatMap,
    List.flatMap_eq_nil_iff.2, Function.comp_def]

/-- All intervals of the open part: those of the corners and those of the open boundaries. -/
theorem perm_cutSlot :
    (((List.finRange β.numClosed).flatMap fun c => (List.finRange (w c).length).map fun k =>
        cutSlot β w (.inr ⟨c, k⟩)) ++
      (List.finRange β.numOpen).map fun o => cutSlot β w (.inl o)).Perm
      (List.finRange (cutBoundary β w).numOpen) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun i => ?_
  · refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun c _ => (List.nodup_finRange _).map
      fun a b e => by simpa using (cutSlot β w).injective e,
      (List.nodup_finRange _).imp fun {a b} hab x hx hx' => ?_⟩,
      (List.nodup_finRange _).map fun a b e => Sum.inl.inj ((cutSlot β w).injective e), ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k', -, e⟩ := List.mem_map.1 hx'
      exact hab (congrArg Sigma.fst (Sum.inr.inj ((cutSlot β w).injective e))).symm
    · intro x hx y hy
      obtain ⟨c, -, hk⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hk
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hy
      exact fun e => Sum.inr_ne_inl ((cutSlot β w).injective e)
  · refine iff_of_true ?_ (List.mem_finRange i)
    obtain ⟨z, rfl⟩ := (cutSlot β w).surjective i
    cases z with
    | inl o => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange o))
    | inr z =>
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨z.1, List.mem_finRange _, ?_⟩)
      exact List.mem_map.2 ⟨z.2, List.mem_finRange _, rfl⟩

/-- **The generator is a surface.** -/
theorem isNodal_genCell (hw : ∀ c, w c ≠ []) : (genCell w).IsNodal := by
  have hp := perm_cutSlot w
  refine isNodal_append_strips rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [slots_genAnnuli]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · have h := (List.Nodup.of_append_left (hp.nodup_iff.2 (List.nodup_finRange _))).map
        Fin.val_injective
      simpa [List.map_flatMap, Function.comp_def] using h
    · simp only [genStrips, List.flatMap_map]
      refine List.nodup_flatMap.2 ⟨fun o _ => by simp, ?_⟩
      refine (List.nodup_finRange _).imp fun {a b} hab x hx hx' => ?_
      have := Fin.val_ne_of_ne hab
      simp at hx hx'
      omega
    · intro x hx y hy
      obtain ⟨c, -, hk⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hk
      have := (cutSlot β w (.inr ⟨c, k⟩)).isLt
      simp [genStrips] at hy
      obtain ⟨o, rfl | rfl⟩ := hy <;> omega
  · rw [slots_genAnnuli]
    refine List.Perm.of_eq ?_
    simp [genAnnuli, List.flatMap_map, List.flatMap_assoc, CellItem.ends,
      List.flatMap_eq_nil_iff.2, ← List.map_eq_flatMap]
  · refine List.Perm.of_eq ?_
    simp [genAnnuli, List.filterMap_map, List.filterMap_flatMap, CellItem.annulusIndex,
      Function.comp_def, List.flatMap_eq_nil_iff.2]
  · refine (List.Perm.of_eq ?_).trans hp
    simp [genAnnuli, genStrips, List.filterMap_map, List.filterMap_flatMap, CellItem.openInIndex,
      Function.comp_def, List.map_flatMap]
  · simp [genAnnuli, genStrips, List.filterMap_map, List.filterMap_flatMap, CellItem.openOutIndex,
      Function.comp_def, List.flatMap_eq_nil_iff.2]
  · simp [genAnnuli]
  · intro c v hv
    simp [genAnnuli] at hv
    obtain rfl := hv
    simpa using hw c
  · simp [genAnnuli]
  · intro z hz
    simp [genAnnuli, CellItem.word] at hz
    obtain ⟨c, k, rfl⟩ := hz
    simp
  · intro o a ha
    obtain ⟨c, k, rfl, rfl⟩ : ∃ c k, cutSlot β w (.inr ⟨c, k⟩) = o ∧
        (cutSlot β w (.inr ⟨c, k⟩)).val = a := by
      simpa [genAnnuli] using ha
    refine ⟨(cutSlot β w (.inr ⟨c, prevCorner k⟩)).val,
      .annulus c ((List.finRange (w c).length).map fun k =>
        ((cutSlot β w (.inr ⟨c, k⟩)).val, some ((w c).get k))),
      List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩), ?_, ?_, ?_⟩
    · exact List.mem_map.2 ⟨prevCorner k, List.mem_finRange _, by simp⟩
    · exact List.mem_map.2 ⟨k, List.mem_finRange _, by simp⟩
    · set f : Fin (w c).length → ℕ := fun k => (cutSlot β w (.inr ⟨c, k⟩)).val with hf
      have hinj : Function.Injective f := fun a b e => by
        simpa using (cutSlot β w).injective (Fin.ext e)
      have hnd : (List.finRange (w c).length).Nodup := List.nodup_finRange _
      have hstep : (List.finRange (w c).length).formPerm (prevCorner k) = k := by
        obtain ⟨i, hi⟩ : ∃ i : ℕ, i = (prevCorner k).val := ⟨_, rfl⟩
        have hget : (List.finRange (w c).length)[i]'(by simp [hi]) = prevCorner k := by
          simp [hi]
        rw [← hget, List.formPerm_apply_getElem _ hnd]
        simp only [List.getElem_finRange, List.length_finRange, hi]
        exact Fin.ext (prevCorner_add_one k)
      have := (infix_formPerm hnd (List.mem_finRange (prevCorner k))).map f
      rw [hstep] at this
      simpa [CellItem.word, List.map_map, Function.comp_def, List.map_append] using this
  · simp [genAnnuli]
  · simp [genStrips]

/-- The generator has the degree of its words. -/
theorem degree_genCell (d : ℤ) : (genCell w).degree d = wordDegree w := by
  rw [genCell, degree_append_strips, wordDegree, Fin.sum_univ_def]
  simp [genAnnuli, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
    List.flatMap_def, List.sum_flatten, Function.comp_def]

end Generator

end ChainFactorization.CellList
