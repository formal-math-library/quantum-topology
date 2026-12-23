/-
A cell followed by a generating disc beside strips.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueStrips
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationClosure

/-!
# Merging a disc into a cell

Composing a cell with a generating disc beside strips puts the disc into the cell: its outgoing
boundaries come last and the last outgoing boundaries of the cell become edges into it.

## Main definitions

* `ChainFactorization.mergeDisc`: the composite, strips absorbed.

## Main statements

* `ChainFactorization.upToSign_mergeDisc`: it is alike the composite.
-/

universe w u

namespace ChainFactorization

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α : OpenClosedBoundary L}

/-- An interval of the first of two sequences among those of both. -/
def liftSlot (c s : List (L × L)) (o : Fin (openBoundary c).numOpen) :
    Fin (openBoundary (c ++ s)).numOpen :=
  (appendIso c s).intervals (Fin.castAdd (openBoundary s).numOpen o)

/-- An interval of the second of two sequences among those of both. -/
def blockEndSlot (c s : List (L × L)) (i : Fin (openBoundary s).numOpen) :
    Fin (openBoundary (c ++ s)).numOpen :=
  (appendIso c s).intervals (Fin.natAdd (openBoundary c).numOpen i)

/-- The branes of an interval of the first sequence. -/
theorem liftSlot_ends (c s : List (L × L)) (o : Fin (openBoundary c).numOpen) :
    (openBoundary (c ++ s)).src (liftSlot c s o) = (openBoundary c).src o ∧
      (openBoundary (c ++ s)).tgt (liftSlot c s o) = (openBoundary c).tgt o :=
  ⟨((appendIso c s).src_eq _).trans (Fin.append_left _ _ o),
    ((appendIso c s).tgt_eq _).trans (Fin.append_left _ _ o)⟩

/-- The branes of an interval of the second sequence. -/
theorem blockEndSlot_ends (c s : List (L × L)) (i : Fin (openBoundary s).numOpen) :
    (openBoundary (c ++ s)).src (blockEndSlot c s i) = (openBoundary s).src i ∧
      (openBoundary (c ++ s)).tgt (blockEndSlot c s i) = (openBoundary s).tgt i :=
  ⟨((appendIso c s).src_eq _).trans (Fin.append_right _ _ i),
    ((appendIso c s).tgt_eq _).trans (Fin.append_right _ _ i)⟩

/-- Every interval of two sequences is one of the first or one of the second. -/
theorem slot_cases {c s : List (L × L)} (o : Fin (openBoundary (c ++ s)).numOpen) :
    (∃ p, liftSlot c s p = o) ∨ ∃ i, blockEndSlot c s i = o := by
  obtain ⟨z, rfl⟩ := (appendIso c s).intervals.surjective o
  induction z using Fin.addCases with
  | left p => exact .inl ⟨p, rfl⟩
  | right i => exact .inr ⟨i, rfl⟩

/-- A function on the intervals of two sequences, given on each. -/
def slotElim (c s : List (L × L)) {X : Type*} (f : Fin (openBoundary c).numOpen → X)
    (g : Fin (openBoundary s).numOpen → X) (o : Fin (openBoundary (c ++ s)).numOpen) : X :=
  Fin.addCases f g ((appendIso c s).intervals.symm o)

/-- An interval of the first sequence is read by the first function. -/
@[simp]
theorem slotElim_liftSlot (c s : List (L × L)) {X : Type*}
    (f : Fin (openBoundary c).numOpen → X) (g : Fin (openBoundary s).numOpen → X)
    (p : Fin (openBoundary c).numOpen) : slotElim c s f g (liftSlot c s p) = f p :=
  (congrArg _ ((appendIso c s).intervals.symm_apply_apply _)).trans (Fin.addCases_left p)

/-- An interval of the second sequence is read by the second function. -/
@[simp]
theorem slotElim_blockEndSlot (c s : List (L × L)) {X : Type*}
    (f : Fin (openBoundary c).numOpen → X) (g : Fin (openBoundary s).numOpen → X)
    (i : Fin (openBoundary s).numOpen) : slotElim c s f g (blockEndSlot c s i) = g i :=
  (congrArg _ ((appendIso c s).intervals.symm_apply_apply _)).trans (Fin.addCases_right i)

/-- An item of a cell in its composite with a disc beside strips, `s` being consumed. -/
def mergeItem (c s t : List (L × L)) :
    CellItem L (Fin (openBoundary (c ++ s)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (openBoundary (c ++ s)).numOpen) →
      CellItem L (Fin (openBoundary (c ++ t)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (openBoundary (c ++ t)).numOpen)
  | .freeDisc m => .freeDisc m
  | .disc w => .disc (w.map (Prod.map (2 * ·) id))
  | .annulus a _ => a.elim0
  | .edge a b => .edge (2 * a) (2 * b)
  | .closedIn a x => .closedIn a (2 * x)
  | .openIn o a => .openIn o (2 * a)
  | .openOut o a => slotElim c s (fun p => .openOut (liftSlot c t p) (2 * a))
      (fun i => .edge (4 * i.val + 3) (2 * a)) o

/-- The items of a disc in a composite. -/
def discHead (α : OpenClosedBoundary L) (c : List (L × L)) (g : Disc L) :
    CellList α (openBoundary (c ++ g.target)) :=
  .disc (g.branes.zipIdx.map fun p => (4 * p.2 + 3, some p.1)) ::
    (List.finRange (openBoundary g.target).numOpen).map fun j =>
      .openOut (blockEndSlot c g.target j) (4 * (g.source.length + j.val) + 3)

/-- A cell followed by a disc beside strips, with the strips absorbed. -/
def mergeDisc (c : List (L × L)) (g : Disc L)
    (l : CellList α (openBoundary (c ++ g.source))) : CellList α (openBoundary (c ++ g.target)) :=
  discHead α c g ++ l.map (mergeItem c g.source g.target)

/-- **Merging is composing**: the merged cell is alike the composite. -/
theorem upToSign_mergeDisc {c : List (L × L)} {g : Disc L}
    {l : CellList α (openBoundary (c ++ g.source))} (hl : l.IsNodal) :
    UpToSign K d (openGlue l (g.cellBeside c)) (mergeDisc c g l) := by
  let S : List (Fin (openBoundary (c ++ g.source)).numOpen ×
      Fin (openBoundary (c ++ g.target)).numOpen × (ℕ × Option L) × (ℕ × Option L)) :=
    (List.finRange (openBoundary c).numOpen).map fun o =>
      (liftSlot c g.source o, liftSlot c g.target o,
        (2 * (2 * (2 * o.val)), some ((openBoundary c).tgt o)),
        (2 * (2 * (2 * o.val + 1)), some ((openBoundary c).src o)))
  let X : CellList (openBoundary (c ++ g.source)) (openBoundary (c ++ g.target)) :=
    .disc (g.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)) ::
      ((List.finRange (openBoundary g.target).numOpen).map fun j =>
        .openOut (blockEndSlot c g.target j) (2 * (g.source.length + j.val) + 1)) ++
      (List.finRange (openBoundary g.source).numOpen).map fun i =>
        .openIn (blockEndSlot c g.source i) (2 * i.val + 1)
  let φ : Fin (openBoundary (c ++ g.source)).numOpen →
      Option (Fin (openBoundary (c ++ g.target)).numOpen) :=
    slotElim c g.source (fun p => some (liftSlot c g.target p)) fun _ => none
  have hr : g.cellBeside c = S.flatMap thinStrip ++ X := by
    have h0 : List.finRange (openBoundary c).numClosed = [] := rfl
    simp only [Disc.cellBeside, CellList.reindex, disjointUnion_eq, relabelling, h0,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_flatMap, List.map_map, S, X,
      List.flatMap_map]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun o _ => ?_) ?_
    · simp [thinStrip, leftItem, CellItem.transport, liftSlot]
    · simp [Disc.cell, rightItem, CellItem.transport, blockEndSlot, Function.comp_def, Prod.map]
  have hφ : ∀ o o', φ o = some o' ↔ ∃ s ∈ S, s.1 = o ∧ s.2.1 = o' := by
    intro o o'
    simp only [S, List.mem_map, List.mem_finRange, true_and]
    rcases slot_cases o with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · simp only [φ, slotElim_liftSlot, Option.some.injEq]
      refine ⟨fun h => ⟨_, ⟨p, rfl⟩, rfl, h⟩, ?_⟩
      rintro ⟨_, ⟨q, rfl⟩, hq, rfl⟩
      have := congrArg (slotElim c g.source (X := Option _) some fun _ => none) hq
      simp only [slotElim_liftSlot, Option.some.injEq] at this
      rw [this]
    · simp only [φ, slotElim_blockEndSlot, reduceCtorEq, false_iff]
      rintro ⟨_, ⟨q, rfl⟩, hq, -⟩
      have := congrArg (slotElim c g.source (X := Bool) (fun _ => true) fun _ => false) hq
      simp at this
  have hs := g.isNodal_cellBeside c
  have hin : ∀ i, inSlot (g.cellBeside c) (blockEndSlot c g.source i) = some (2 * i.val + 1) :=
    fun i => hs.inSlot_eq (by
      rw [hr]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)))
  obtain ⟨⟨h₁, hdeg⟩, e⟩ := cellClass_openGlue_strips_right (K := K) (d := d) rfl S X φ hφ hl
    (hr ▸ hs) rfl
  rw [← hr] at h₁ hdeg e
  have hres : X.filterMap (glueRightItem (α := α)) ++
      l.filterMap (passStripItem (g.cellBeside c) φ) = mergeDisc c g l := by
    simp only [X, mergeDisc, discHead, List.cons_append, List.filterMap_cons, glueRightItem,
      List.filterMap_append, List.filterMap_map, List.map_map]
    refine congrArg₂ List.cons (congrArg _ (List.map_congr_left fun p _ => ?_))
      (congrArg₂ (· ++ ·) ?_ ?_)
    · simp only [Function.comp_apply, Prod.map_apply, id_eq]
      exact Prod.ext (by ring) rfl
    · refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.2 fun i _ => rfl)).trans
        ((List.append_nil _).trans ?_)
      rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun j _ => ?_
      simp only [Function.comp_apply, glueRightItem, Option.some.injEq, CellItem.openOut.injEq,
        true_and]
      ring
    · rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun x _ => ?_
      cases x with
      | annulus a w => exact a.elim0
      | openOut o a =>
        rcases slot_cases o with ⟨p, rfl⟩ | ⟨i, rfl⟩
        · simp [passStripItem, φ, mergeItem]
        · simp [passStripItem, φ, mergeItem, glueLeftItem, hin]
          ring
      | _ => simp [passStripItem, glueLeftItem, mergeItem]
  rw [hres] at h₁ hdeg e
  refine ⟨h₁, 1, ?_⟩
  rw [Units.val_one, Int.cast_one, chains_one_smul, chainClass_eq_lof rfl, chainClass_eq_lof hdeg,
    e]

/-- **A property kept by gluing passes to merged cells.** -/
theorem IsGenerationClosed.mergeDisc
    {Q : ∀ a b : List (L × L), CellList (openBoundary a) (openBoundary b) → Prop}
    (hQ : IsGenerationClosed K d Q) {a c : List (L × L)} {g : Disc L}
    {l : CellList (openBoundary a) (openBoundary (c ++ g.source))} (hl : l.IsNodal)
    (h : Q a (c ++ g.source) l) : Q a (c ++ g.target) (mergeDisc c g l) :=
  hQ.upToSign
    ((upToSign_mergeDisc hl).symm (hl.openGlue rfl (g.isNodal_cellBeside c)))
    (hQ.glue hl (g.isNodal_cellBeside c) h (hQ.disc c g))

end ChainFactorization
