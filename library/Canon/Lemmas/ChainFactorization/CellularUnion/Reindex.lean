import Canon.ChainFactorization.BoundaryIso
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary

/-!
# Relabelling the boundaries of cells

An identification of two boundary objects, that is bijections of their closed and of their open
boundaries respecting the branes, moves cells between them; this respects surfaces, degrees and
relations.

## Main statements

* `ChainFactorization.CellList.isNodal_reindex_iff`: a relabelled list is a surface iff the list
  is one.
* `ChainFactorization.respectsRelations_reindex`: relabelling respects the relations.
-/

universe w u

namespace ChainFactorization

variable {L : Type u}

namespace BoundaryIso

variable {α β γ α' β' : OpenClosedBoundary L}

/-- The identity identification. -/
def refl (α : OpenClosedBoundary L) : BoundaryIso α α :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- The inverse identification. -/
def symm (e : BoundaryIso α β) : BoundaryIso β α where
  closed := e.closed.symm
  intervals := e.intervals.symm
  src_eq o := by rw [← e.src_eq, Equiv.apply_symm_apply]
  tgt_eq o := by rw [← e.tgt_eq, Equiv.apply_symm_apply]

/-- The composite of two identifications. -/
def trans (e : BoundaryIso α β) (e' : BoundaryIso β γ) : BoundaryIso α γ where
  closed := e.closed.trans e'.closed
  intervals := e.intervals.trans e'.intervals
  src_eq o := (e'.src_eq _).trans (e.src_eq o)
  tgt_eq o := (e'.tgt_eq _).trans (e.tgt_eq o)

/-- The identification of unions that is `e` on the first and `e'` on the second part. -/
def union (e : BoundaryIso α α') (e' : BoundaryIso β β') :
    BoundaryIso (α.union β) (α'.union β') where
  closed := (finSumFinEquiv.symm.trans (e.closed.sumCongr e'.closed)).trans finSumFinEquiv
  intervals := (finSumFinEquiv.symm.trans (e.intervals.sumCongr e'.intervals)).trans finSumFinEquiv
  src_eq o := by
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := α.numOpen) (n := β.numOpen)).surjective o
    change Fin.append α'.src β'.src (finSumFinEquiv
        (Sum.map e.intervals e'.intervals (finSumFinEquiv.symm (finSumFinEquiv x)))) =
      Fin.append α.src β.src (finSumFinEquiv x)
    rw [Equiv.symm_apply_apply]
    cases x <;> simp [e.src_eq, e'.src_eq]
  tgt_eq o := by
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := α.numOpen) (n := β.numOpen)).surjective o
    change Fin.append α'.tgt β'.tgt (finSumFinEquiv
        (Sum.map e.intervals e'.intervals (finSumFinEquiv.symm (finSumFinEquiv x)))) =
      Fin.append α.tgt β.tgt (finSumFinEquiv x)
    rw [Equiv.symm_apply_apply]
    cases x <;> simp [e.tgt_eq, e'.tgt_eq]

theorem union_intervals_castAdd (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (o : Fin α.numOpen) :
    (union e e').intervals (Fin.castAdd β.numOpen o) = Fin.castAdd β'.numOpen (e.intervals o) := by
  change finSumFinEquiv (Sum.map e.intervals e'.intervals
    (finSumFinEquiv.symm (Fin.castAdd β.numOpen o))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  simp

theorem union_intervals_natAdd (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (o : Fin β.numOpen) :
    (union e e').intervals (Fin.natAdd α.numOpen o) = Fin.natAdd α'.numOpen (e'.intervals o) := by
  change finSumFinEquiv (Sum.map e.intervals e'.intervals
    (finSumFinEquiv.symm (Fin.natAdd α.numOpen o))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  simp

theorem union_closed_castAdd (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (c : Fin α.numClosed) :
    (union e e').closed (Fin.castAdd β.numClosed c) = Fin.castAdd β'.numClosed (e.closed c) := by
  change finSumFinEquiv (Sum.map e.closed e'.closed
    (finSumFinEquiv.symm (Fin.castAdd β.numClosed c))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  simp

theorem union_closed_natAdd (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (c : Fin β.numClosed) :
    (union e e').closed (Fin.natAdd α.numClosed c) = Fin.natAdd α'.numClosed (e'.closed c) := by
  change finSumFinEquiv (Sum.map e.closed e'.closed
    (finSumFinEquiv.symm (Fin.natAdd α.numClosed c))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  simp

/-- The exchange of the two parts of a union. -/
def swap (α β : OpenClosedBoundary L) : BoundaryIso (α.union β) (β.union α) where
  closed := finAddFlip
  intervals := finAddFlip
  src_eq o := by
    induction o using Fin.addCases with
    | left i =>
      exact ((congrArg (Fin.append β.src α.src) (finAddFlip_apply_castAdd i β.numOpen)).trans
        (Fin.append_right _ _ i)).trans (Fin.append_left α.src β.src i).symm
    | right i =>
      exact ((congrArg (Fin.append β.src α.src) (finAddFlip_apply_natAdd i α.numOpen)).trans
        (Fin.append_left _ _ i)).trans (Fin.append_right α.src β.src i).symm
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i =>
      exact ((congrArg (Fin.append β.tgt α.tgt) (finAddFlip_apply_castAdd i β.numOpen)).trans
        (Fin.append_right _ _ i)).trans (Fin.append_left α.tgt β.tgt i).symm
    | right i =>
      exact ((congrArg (Fin.append β.tgt α.tgt) (finAddFlip_apply_natAdd i α.numOpen)).trans
        (Fin.append_left _ _ i)).trans (Fin.append_right α.tgt β.tgt i).symm

/-- The rebracketing of a threefold union. -/
def assoc (α β γ : OpenClosedBoundary L) :
    BoundaryIso ((α.union β).union γ) (α.union (β.union γ)) where
  closed := finCongr (Nat.add_assoc _ _ _)
  intervals := finCongr (Nat.add_assoc _ _ _)
  src_eq o := by
    simp only [OpenClosedBoundary.union, Fin.append_assoc]
    rfl
  tgt_eq o := by
    simp only [OpenClosedBoundary.union, Fin.append_assoc]
    rfl

end BoundaryIso

namespace CellList

variable {α β α' β' : OpenClosedBoundary L}

/-- A cell with its boundaries relabelled. -/
def reindex (e : BoundaryIso α α') (f : BoundaryIso β β') (l : CellList α β) : CellList α' β' :=
  l.map (CellItem.transport id f.closed e.closed e.intervals f.intervals)

variable (e : BoundaryIso α α') (f : BoundaryIso β β') (l : CellList α β)

theorem flatMap_word_reindex :
    (l.reindex e f).flatMap CellItem.word = l.flatMap CellItem.word := by
  simp [reindex, List.flatMap_map, CellItem.word_transport]

theorem slots_reindex : (l.reindex e f).slots = l.slots := by
  simp only [slots, flatMap_word_reindex]

theorem flatMap_ends_reindex :
    (l.reindex e f).flatMap CellItem.ends = l.flatMap CellItem.ends := by
  simp [reindex, List.flatMap_map, CellItem.ends_transport]

theorem next_reindex : (l.reindex e f).next = l.next := by
  rw [next, next, CellItem.nextSlot, CellItem.nextSlot, reindex, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => by simp [CellItem.word_transport])

theorem opposite_reindex : (l.reindex e f).opposite = l.opposite := by
  rw [opposite, opposite, CellItem.oppositeEnd, CellItem.oppositeEnd, reindex, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => by cases x <;> rfl)

theorem faceStep_reindex : (l.reindex e f).faceStep = l.faceStep := by
  simp only [faceStep, next_reindex, opposite_reindex]

theorem labelAfter_reindex (a : ℕ) : (l.reindex e f).labelAfter a = l.labelAfter a := by
  simp only [labelAfter, flatMap_word_reindex]

theorem labelBefore_reindex (a : ℕ) : (l.reindex e f).labelBefore a = l.labelBefore a := by
  simp only [labelBefore, labelAfter_reindex, next_reindex]

theorem closedInSlots_reindex : (l.reindex e f).closedInSlots = l.closedInSlots := by
  simp [closedInSlots, reindex, List.filterMap_map, Function.comp_def,
    CellItem.closedInIndex_transport, List.map_filterMap]

/-- Renumbering the boundary keeps the degree. -/
theorem degree_reindex (d : ℤ) : (l.reindex e f).degree d = l.degree d := by
  rw [degree, degree, reindex, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun x _ => CellItem.degree_transport _ _ _ _ _ x d)

theorem IsNodal.reindex {l : CellList α β} (hl : l.IsNodal) :
    (l.reindex e f).IsNodal := by
  have hperm : ∀ {n m : ℕ} (k : Fin n ≃ Fin m) {a : List (Fin n)},
      a.Perm (List.finRange n) → (a.map k).Perm (List.finRange m) := fun k a ha =>
    (ha.map k).trans (List.perm_iff_count.2 fun x => by
      rw [List.count_eq_one_of_mem ((List.nodup_finRange _).map k.injective)
          (List.mem_map.2 ⟨k.symm x, List.mem_finRange _, k.apply_symm_apply x⟩),
        List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange x)])
  exact ⟨by rw [slots_reindex]; exact hl.nodup_slots,
    by rw [flatMap_ends_reindex, slots_reindex]; exact hl.ends_perm, by
      rw [CellList.reindex, filterMap_index _ _ _ f.closed
        (CellItem.annulusIndex_transport _ _ _ _ _)]
      exact hperm _ hl.annulus_perm, by
      rw [CellList.reindex, filterMap_index _ _ _ (Prod.map e.closed id)
        (CellItem.closedInIndex_transport _ _ _ _ _), List.map_map]
      simpa [List.map_map, Function.comp_def] using hperm e.closed hl.closedIn_perm, by
      rw [CellList.reindex, filterMap_index _ _ _ (Prod.map e.intervals id)
        (CellItem.openInIndex_transport _ _ _ _ _), List.map_map]
      simpa [List.map_map, Function.comp_def] using hperm e.intervals hl.openIn_perm, by
      rw [CellList.reindex, filterMap_index _ _ _ (Prod.map f.intervals id)
        (CellItem.openOutIndex_transport _ _ _ _ _), List.map_map]
      simpa [List.map_map, Function.comp_def] using hperm f.intervals hl.openOut_perm,
    fun w hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa using hl.disc_ne_nil _ hx, fun c w hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa using hl.annulus_ne_nil _ _ hx, fun a b hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa [labelAfter_reindex, labelBefore_reindex] using hl.edge_labels _ _ hx, fun o a hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa [labelAfter_reindex, labelBefore_reindex, e.src_eq, e.tgt_eq] using
        hl.openIn_labels _ _ hx, fun o a hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa [labelAfter_reindex, labelBefore_reindex, f.src_eq, f.tgt_eq] using
        hl.openOut_labels _ _ hx, fun c a hw => by
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hw
      cases x <;> cases hxe
      simpa [labelAfter_reindex, labelBefore_reindex] using hl.closedIn_labels _ _ hx, by
      simpa only [slots_reindex, labelAfter_reindex, closedInSlots_reindex, faceStep_reindex]
        using hl.closed_face, by
      simpa only [closedInSlots_reindex, faceStep_reindex] using hl.closed_face_unique⟩

theorem reindex_symm_reindex : (l.reindex e f).reindex e.symm f.symm = l := by
  rw [reindex, reindex, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  cases x <;> simp [CellItem.transport, BoundaryIso.symm]

/-- Renumbering the boundary keeps being a surface. -/
theorem isNodal_reindex_iff : (l.reindex e f).IsNodal ↔ l.IsNodal :=
  ⟨fun h => by simpa [reindex_symm_reindex] using h.reindex e.symm f.symm, fun h => h.reindex e f⟩

theorem reindex_mapSlots (g : ℕ → ℕ) :
    CellList.reindex e f (l.map (CellItem.mapSlots g)) =
      (l.reindex e f).map (CellItem.mapSlots g) := by
  rw [reindex, reindex, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases x <;> simp [CellItem.transport, CellItem.mapSlots]

end CellList

open CellItem in
/-- A relation persists after relabelling the boundaries. -/
theorem CellRelation.reindex {d : ℤ} {α β α' β' : OpenClosedBoundary L} (e : BoundaryIso α α')
    (f : BoundaryIso β β') {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l') :
    CellRelation d (l.reindex e f) c (l'.reindex e f) := by
  cases h with
  | rename l σ =>
    rw [CellList.reindex_mapSlots]
    exact CellRelation.rename _ σ
  | exchange pre post x y =>
    simp only [CellList.reindex, List.map_append, List.map_cons]
    rw [← degree_transport id f.closed e.closed e.intervals f.intervals x d,
      ← degree_transport id f.closed e.closed e.intervals f.intervals y d]
    exact CellRelation.exchange _ _ _ _
  | rotate pre post q t =>
    have := CellRelation.rotate (d := d) (pre.map (transport id f.closed e.closed e.intervals
      f.intervals)) (post.map (transport id f.closed e.closed e.intervals f.intervals)) q t
    simpa [CellList.reindex, transport, rotationSign] using this
  | reverse pre post a b =>
    simp only [CellList.reindex, List.map_append, List.map_cons]
    exact CellRelation.reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hne =>
    have := CellRelation.absorbBivalent (d := d) (pre.map (transport id f.closed e.closed
      e.intervals f.intervals)) (post.map (transport id f.closed e.closed e.intervals
      f.intervals)) a b y la lb hne
    convert this using 1
    · simp [CellList.reindex, transport]
    · simp only [CellList.reindex, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) ?_ ?_ <;>
      · exact List.map_congr_left fun x _ => transport_mapEnds _ _ _ _ _ x fun _ => rfl
  | absorbUnit pre post a b la lb q r hla hlast =>
    simp only [CellList.reindex, List.map_append, List.map_cons]
    exact CellRelation.absorbUnit _ _ _ _ _ _ _ _ hla (by simpa using hlast)
  | absorbUnitPair pre post a b x lb hlb =>
    simp only [CellList.reindex, List.map_append, List.map_cons]
    exact CellRelation.absorbUnitPair _ _ _ _ _ _ hlb
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    simp only [CellList.reindex, List.map_append, List.map_cons]
    exact CellRelation.unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) hla
      (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    have := CellRelation.unitAtAnnulus (d := d) (pre.map (transport id f.closed e.closed
      e.intervals f.intervals)) (post.map (transport id f.closed e.closed e.intervals
      f.intervals)) a b la lb (f.closed c) v w hv hla hlast
    simpa [CellList.reindex, transport] using this

/-- The chain of a relabelled cell respects the relations. -/
theorem respectsRelations_reindex {K : Type w} [CommRing K] {d : ℤ}
    {α β α' β' : OpenClosedBoundary L} (e : BoundaryIso α α') (f : BoundaryIso β β') :
    RespectsRelations K d fun l : CellList α β => chainClass K d (l.reindex e f) := by
  intro l c l' hl h
  refine ⟨fun _ hd => chainClass_eq_smul (hl.reindex e f) ?_ (h.reindex e f),
    fun h' => chainClass_eq_zero_of_relation (hl.reindex e f) ?_ (h.reindex e f)⟩
  · rw [CellList.degree_reindex, CellList.degree_reindex, hd]
  · rw [CellList.degree_reindex, CellList.degree_reindex, CellList.isNodal_reindex_iff]
    exact h'

end ChainFactorization
