/-
The cell of a disc feeding another one.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueStrips
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMerge
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Join

/-!
# The cell of a join

The composite of a disc between sequences with a second disc is the cell of the two discs joined
by edges, the second disc first, the strips being absorbed.

* `joinCell`, `joinSlot`: the cell.
* `joinHom_hom`: it is the composite.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The slot of an incoming interval of a join. -/
def joinSlot (g : Disc L) (P : List (L × L)) (k : ℕ) : ℕ :=
  if k < P.length then 2 * k + 1
  else if k < P.length + g.source.length then 4 * (k - P.length) + 2
  else 2 * (k - g.source.length + g.target.length) + 1

/-- The two discs of a join, with their edges and their outgoing intervals. -/
def joinFront (g h : Disc L) (P R : List (L × L)) :
    CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
  .disc (h.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)) ::
    ((List.finRange (openBoundary h.target).numOpen).map fun j =>
      .openOut j (2 * (h.source.length + j.val) + 1)) ++
    .disc (g.branes.zipIdx.map fun p => (4 * p.2 + 2, some p.1)) ::
      (List.finRange (openBoundary g.target).numOpen).map fun j =>
        .edge (2 * (P.length + j.val) + 1) (4 * (g.source.length + j.val) + 2)

/-- The cell of a join. -/
def joinCell (g h : Disc L) (P R : List (L × L)) :
    CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
  joinFront g h P R ++
    (List.finRange (openBoundary ((P ++ g.source) ++ R)).numOpen).map fun k =>
      .openIn k (joinSlot g P k.val)

/-- Where exchanging the last two of three sequences sends an interval. -/
theorem swapLast_intervals_val (α β γ : List (L × L))
    (o : Fin (openBoundary ((α ++ β) ++ γ)).numOpen) :
    ((IntervalPerm.swapLast α β γ).boundaryIso.intervals o).val =
      if o.val < α.length then o.val else
        if o.val < α.length + β.length then o.val + γ.length else o.val - β.length :=
  IntervalPerm.pos_swapLast α β γ o

/-- The same followed by an equality of sequences. -/
theorem swapLast_ofEq_intervals_val (α β γ : List (L × L)) {δ : List (L × L)}
    (hδ : (α ++ γ) ++ β = δ) (o : Fin (openBoundary ((α ++ β) ++ γ)).numOpen) :
    (((IntervalPerm.swapLast α β γ).trans (IntervalPerm.ofEq hδ)).boundaryIso.intervals o).val =
      if o.val < α.length then o.val else
        if o.val < α.length + β.length then o.val + γ.length else o.val - β.length :=
  IntervalPerm.pos_swapLast α β γ o

/-- Incoming boundaries may be listed in any order. -/
theorem chainClass_perm_openIn {α β : OpenClosedBoundary L} (pre : CellList α β)
    (f : Fin α.numOpen → ℕ) {S S' : List (Fin α.numOpen)} (h : S.Perm S') :
    chainClass K d (pre ++ S.map fun k => .openIn k (f k)) =
      chainClass K d (pre ++ S'.map fun k => .openIn k (f k)) := by
  have e := chainClass_perm_blocks (K := K) (d := d) pre
    (h.map fun k => [(CellItem.openIn k (f k) :
      CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))])
    fun B hB => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hB
      simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  simpa [← List.flatMap_def, ← List.map_eq_flatMap] using e

/-- **The cell of a join is the composite.** -/
theorem joinHom_hom (g h : Disc L) (P R : List (L × L))
    (hh : (P ++ g.target) ++ R = h.source) :
    ((joinHom g h P R hh :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ openObject h.target).hom =
      chainClass K d (joinCell g h P R)) ∧
      (joinCell g h P R).IsNodal := by
  set σ₁ := IntervalPerm.swapLast P g.source R
  set τ := (IntervalPerm.swapLast P R g.target).trans (IntervalPerm.ofEq hh)
  set e : BoundaryIso (openBoundary ((P ++ R) ++ g.source)) (openBoundary ((P ++ g.source) ++ R)) :=
    (IntervalPerm.swapLast P R g.source).boundaryIso
  set f : BoundaryIso (openBoundary ((P ++ R) ++ g.target)) (openBoundary h.source) :=
    τ.boundaryIso
  have hcb := g.isNodal_cellBeside (P ++ R)
  have hsymm : σ₁.boundaryIso.symm = e := by
    refine boundaryIso_ext rfl fun o => ?_
    refine congrArg Fin.val (σ₁.boundaryIso.intervals.symm_apply_eq.2 (Fin.ext ?_))
    simp only [e, σ₁, swapLast_intervals_val]
    have ho : o.val < ((P ++ R) ++ g.source).length := o.isLt
    simp only [List.length_append] at ho
    grind
  let S : List (Fin (openBoundary ((P ++ g.source) ++ R)).numOpen ×
      Fin (openBoundary h.source).numOpen × (ℕ × Option L) × (ℕ × Option L)) :=
    (List.finRange (openBoundary (P ++ R)).numOpen).map fun o =>
      (e.intervals (liftSlot (P ++ R) g.source o), f.intervals (liftSlot (P ++ R) g.target o),
        (2 * (2 * (2 * o.val)), some ((openBoundary (P ++ R)).tgt o)),
        (2 * (2 * (2 * o.val + 1)), some ((openBoundary (P ++ R)).src o)))
  let X : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.source) :=
    .disc (g.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)) ::
      ((List.finRange (openBoundary g.target).numOpen).map fun j =>
        .openOut (f.intervals (blockEndSlot (P ++ R) g.target j))
          (2 * (g.source.length + j.val) + 1)) ++
      (List.finRange (openBoundary g.source).numOpen).map fun i =>
        .openIn (e.intervals (blockEndSlot (P ++ R) g.source i)) (2 * i.val + 1)
  have hl : (g.cellBeside (P ++ R)).reindex e f = S.flatMap thinStrip ++ X := by
    have h0 : List.finRange (openBoundary (P ++ R)).numClosed = [] := rfl
    simp only [Disc.cellBeside, CellList.reindex, disjointUnion_eq, relabelling, h0,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_flatMap, List.map_map, S, X,
      List.flatMap_map]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun o _ => ?_) ?_
    · simp [thinStrip, leftItem, CellItem.transport, liftSlot]
    · simp [Disc.cell, rightItem, CellItem.transport, blockEndSlot, Function.comp_def, Prod.map]
  have hl' : CellList.IsNodal (S.flatMap thinStrip ++ X) := hl ▸ hcb.reindex e f
  have hcat : (joinHom g h P R hh :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ openObject h.target).hom =
      chainClass K d (openGlue (S.flatMap thinStrip ++ X) h.cell) := by
    have hm : (permHom σ₁ ≫ discHom g (P ++ R) ≫ permHom τ :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ _).hom =
          chainClass K d (S.flatMap thinStrip ++ X) := by
      show glueChain K d _ _ _ (surfaceRelabel K d σ₁.boundaryIso)
        (glueChain K d _ _ _ (chainClass K d (g.cellBeside (P ++ R)))
          (surfaceRelabel K d τ.boundaryIso)) = _
      rw [surfaceRelabel, surfaceRelabel,
        glueChain_chainClass hcb (isNodal_relabelling_iso τ.boundaryIso),
        glueSum_relabelling_iso_right _ hcb,
        glueChain_chainClass (isNodal_relabelling_iso σ₁.boundaryIso) (hcb.reindex _ _),
        glueSum_relabelling_iso_left _ (hcb.reindex _ _), reindex_reindex,
        BoundaryIso.refl_trans, BoundaryIso.trans_refl, hsymm, hl]
    rw [show (joinHom g h P R hh :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ openObject h.target) =
      (permHom σ₁ ≫ discHom g (P ++ R) ≫ permHom τ) ≫ discCell h by
        simp only [joinHom, betweenHom, Category.assoc, permHom_comp_assoc, σ₁, τ]]
    show glueChain K d (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.source)
        (openBoundary h.target) (permHom σ₁ ≫ discHom g (P ++ R) ≫ permHom τ :
        (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ _).hom (chainClass K d h.cell) = _
    rw [hm, glueChain_chainClass hl' h.isNodal_cell, glueSum_eq_chainClass K d rfl]
  obtain ⟨⟨h₁, hdeg⟩, he⟩ := cellClass_openGlue_strips_left (K := K) (d := d) rfl S X hl'
    h.isNodal_cell rfl
  have hin : ∀ o, inSlot h.cell o = some o.val := fun o => h.isNodal_cell.inSlot_eq
    (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨o, List.mem_finRange _, rfl⟩)))
  -- the incoming intervals of the strips and of the first disc
  let I₁ := (List.finRange (openBoundary (P ++ R)).numOpen).map fun o =>
    e.intervals (liftSlot (P ++ R) g.source o)
  let I₂ := (List.finRange (openBoundary g.source).numOpen).map fun i =>
    e.intervals (blockEndSlot (P ++ R) g.source i)
  let slot : Fin (openBoundary ((P ++ g.source) ++ R)).numOpen →
      CellItem L (Fin (openBoundary h.target).numClosed)
        (Fin (openBoundary ((P ++ g.source) ++ R)).numClosed)
        (Fin (openBoundary ((P ++ g.source) ++ R)).numOpen) (Fin (openBoundary h.target).numOpen) :=
    fun k => .openIn k (joinSlot g P k.val)
  let H : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    .disc (h.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1)) ::
      (List.finRange (openBoundary h.target).numOpen).map fun j =>
        .openOut j (2 * (h.source.length + j.val) + 1)
  let G : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    .disc (g.branes.zipIdx.map fun p => (4 * p.2 + 2, some p.1)) ::
      (List.finRange (openBoundary g.target).numOpen).map fun j =>
        .edge (2 * (P.length + j.val) + 1) (4 * (g.source.length + j.val) + 2)
  have hres : h.cell.filterMap glueRightItem ++
      (S.map fun s => CellItem.openIn s.1 (2 * (inSlot h.cell s.2.1).getD 0 + 1)) ++
        X.filterMap (glueLeftItem (inSlot h.cell)) =
      H ++ I₁.map slot ++ (G ++ I₂.map slot) := by
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · simp only [Disc.cell, List.cons_append, List.filterMap_cons, glueRightItem,
        List.filterMap_append, List.filterMap_map, H]
      refine congrArg₂ List.cons ?_ ?_
      · simp [Function.comp_def, Prod.map]
      · refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.2 fun i _ => rfl)).trans ?_
        simp [Function.comp_def, glueRightItem, List.filterMap_eq_map']
    · simp only [S, I₁, List.map_map, slot]
      refine List.map_congr_left fun o _ => ?_
      simp only [Function.comp_apply, hin, Option.getD_some, CellItem.openIn.injEq, true_and]
      have ho : o.val < (P ++ R).length := o.isLt
      simp only [List.length_append] at ho
      show 2 * (f.intervals (liftSlot (P ++ R) g.target o)).val + 1 =
        joinSlot g P (e.intervals (liftSlot (P ++ R) g.source o)).val
      simp only [e, f, τ, joinSlot, swapLast_ofEq_intervals_val, swapLast_intervals_val]
      rw [show (liftSlot (P ++ R) g.target o).val = o.val from rfl,
        show (liftSlot (P ++ R) g.source o).val = o.val from rfl]
      grind
    · simp only [X, List.cons_append, List.filterMap_cons, glueLeftItem, List.filterMap_append,
        List.filterMap_map, hin, Option.map_some, G, I₂, List.map_map, slot]
      refine congrArg₂ List.cons ?_ (congrArg₂ (· ++ ·) ?_ ?_)
      · simp [Function.comp_def, Prod.map, ← mul_assoc, mul_add]
      · rw [← List.filterMap_eq_map]
        refine List.filterMap_congr fun j _ => ?_
        simp only [Function.comp_apply, glueLeftItem, hin, Option.map_some, Option.some.injEq,
          CellItem.edge.injEq]
        refine ⟨?_, by ring⟩
        have hj : j.val < g.target.length := j.isLt
        show 2 * (f.intervals (blockEndSlot (P ++ R) g.target j)).val + 1 =
          2 * (P.length + j.val) + 1
        simp only [f, τ, swapLast_ofEq_intervals_val]
        rw [show (blockEndSlot (P ++ R) g.target j).val = (P ++ R).length + j.val from rfl]
        simp only [List.length_append]
        grind
      · rw [← List.filterMap_eq_map]
        refine List.filterMap_congr fun i _ => ?_
        simp only [Function.comp_apply, glueLeftItem, Option.some.injEq, CellItem.openIn.injEq,
          true_and]
        have hi : i.val < g.source.length := i.isLt
        show 2 * (2 * i.val + 1) =
          joinSlot g P (e.intervals (blockEndSlot (P ++ R) g.source i)).val
        simp only [e, joinSlot, swapLast_intervals_val]
        rw [show (blockEndSlot (P ++ R) g.source i).val = (P ++ R).length + i.val from rfl]
        simp only [List.length_append]
        grind
  rw [hres] at h₁ hdeg he
  have hperm : (I₁ ++ I₂).Perm
      (List.finRange (openBoundary ((P ++ g.source) ++ R)).numOpen) := by
    have := h₁.openIn_perm
    simpa [H, G, slot, List.filterMap_append, List.filterMap_map, List.filterMap_cons,
      CellItem.openInIndex, Function.comp_def, List.filterMap_eq_map', List.map_map] using this
  have hass : ∀ {E : Type u} (a b c e : List E),
      (a ++ b ++ (c ++ e)).Perm ((a ++ c) ++ (b ++ e)) := fun a b c e => by
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm_assoc b c e).append_left a
  have hpc : (H ++ I₁.map slot ++ (G ++ I₂.map slot)).Perm (joinCell g h P R) :=
    (hass H (I₁.map slot) G (I₂.map slot)).trans
      ((List.Perm.of_eq List.map_append.symm).trans (hperm.map slot) |>.append_left (H ++ G))
  refine ⟨?_, h₁.of_perm hpc⟩
  rw [hcat, chainClass_eq_lof rfl, he, ← chainClass_eq_lof hdeg]
  have hI₁ : CellList.degree (I₁.map slot) d = 0 := by
    simp [CellList.degree, slot, Function.comp_def, CellItem.degree, CellItem.cellDim,
      CellItem.detCount]
  have e₁ := chainClass_move_block (K := K) (d := d) H (I₁.map slot) G (I₂.map slot) hI₁
  refine (congrArg (chainClass K d) (List.append_assoc H _ _)).trans (e₁.trans ?_)
  refine (congrArg (chainClass K d) ((List.append_assoc H G _).symm.trans
    (congrArg ((H ++ G) ++ ·) List.map_append.symm))).trans ?_
  exact chainClass_perm_openIn (H ++ G) _ hperm

end ChainFactorization.TheoryCalabiYau
