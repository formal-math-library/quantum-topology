/-
The cells of the generating discs of the open category.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.IsSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.ChainFactorization.OpenPresentation.SurfaceTags
import Canon.ChainFactorization.CalabiYau.Extended

/-!
# The cells of the generating discs

A sequence of intervals is a boundary object without circles, and a permutation of intervals an
identification of such objects.  Each generating disc is one disc with its incoming intervals at
the first slots and its outgoing ones at the last; beside further intervals it is the union with
their strips.

## Main definitions

* `ChainFactorization.openBoundary`: a sequence of intervals as a boundary object.
* `ChainFactorization.Disc.cell`, `ChainFactorization.Disc.cellBeside`: the cell of a disc, alone
  and beside intervals.

## Main results

* `Disc.isNodal_cell`, `Disc.degree_cell`, and their versions beside intervals.
-/

universe u

namespace ChainFactorization

variable {L : Type u}

/-- A sequence of intervals as a boundary object without circles. -/
def openBoundary (α : List (L × L)) : OpenClosedBoundary L :=
  ⟨0, α.length, fun i => (α.get i).1, fun i => (α.get i).2⟩

/-- The intervals of the object of a sequence are the sequence. -/
theorem openIntervals_openBoundary (α : List (L × L)) : openIntervals (openBoundary α) = α := by
  refine List.ext_getElem (by simp [openIntervals, openBoundary]) fun i h₁ h₂ => ?_
  simp [openIntervals, openBoundary]

/-- The object of a concatenation is the union of the objects. -/
def appendIso (α β : List (L × L)) :
    BoundaryIso ((openBoundary α).union (openBoundary β)) (openBoundary (α ++ β)) where
  closed := finCongr rfl
  intervals := finCongr (List.length_append (as := α) (bs := β)).symm
  src_eq o := by
    induction o using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (Fin.append_left _ _ i).symm
      exact congrArg Prod.fst (List.getElem_append_left i.isLt)
    | right i =>
      refine Eq.trans ?_ (Fin.append_right _ _ i).symm
      refine congrArg Prod.fst ?_
      exact (List.getElem_append_right (as := α) (bs := β) (Nat.le_add_right α.length i.val)).trans
        (by simp; rfl)
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (Fin.append_left _ _ i).symm
      exact congrArg Prod.snd (List.getElem_append_left i.isLt)
    | right i =>
      refine Eq.trans ?_ (Fin.append_right _ _ i).symm
      refine congrArg Prod.snd ?_
      exact (List.getElem_append_right (as := α) (bs := β) (Nat.le_add_right α.length i.val)).trans
        (by simp; rfl)

/-- A permutation of intervals as an identification of objects. -/
def IntervalPerm.boundaryIso {α β : List (L × L)} (σ : IntervalPerm α β) :
    BoundaryIso (openBoundary α) (openBoundary β) where
  closed := Equiv.refl _
  intervals := σ.equiv
  src_eq o := congrArg Prod.fst (σ.get_equiv o)
  tgt_eq o := congrArg Prod.snd (σ.get_equiv o)

namespace Disc

/-- The branes following the slots of a disc: the incoming intervals come first. -/
def branes : Disc L → List L
  | mult M _ => M.rotate 1
  | unit a => [a]
  | pairing a b => [b, a]
  | copairing a b => [a, b]

/-- A disc has a slot for every interval. -/
theorem length_branes (g : Disc L) : g.branes.length = g.source.length + g.target.length := by
  cases g <;> simp [branes, source, target, arcs]
  omega

/-- An incoming interval runs from the brane before its slot to the brane after it. -/
theorem source_getElem (g : Disc L) (i : ℕ) (h : i < g.source.length) :
    g.source[i] = (g.branes[(i + g.branes.length - 1) % g.branes.length]'(Nat.mod_lt _ (by
      rw [g.length_branes]; omega)), g.branes[i]'(by rw [g.length_branes]; omega)) := by
  cases g with
  | mult M hM =>
    simp only [source, arcs, List.length_zip, List.length_tail] at h
    simp only [source, branes, arcs, List.getElem_zip, List.getElem_tail, List.getElem_rotate,
      List.length_rotate]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
      rw [Nat.mod_add_mod, show i + M.length - 1 + 1 = i + M.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · dsimp only; congr 1
      rw [Nat.mod_eq_of_lt (by omega)]
  | unit a => simp [source] at h
  | copairing a b => simp [source] at h
  | pairing a b =>
    simp [source] at h
    interval_cases i <;> simp [source, branes]

/-- An outgoing interval runs from the brane after its slot to the brane before it. -/
theorem target_getElem (g : Disc L) (o : ℕ) (h : o < g.target.length) :
    g.target[o] = (g.branes[g.source.length + o]'(by rw [g.length_branes]; omega),
      g.branes[(g.source.length + o + g.branes.length - 1) % g.branes.length]'(Nat.mod_lt _ (by
        rw [g.length_branes]; omega))) := by
  cases g with
  | mult M hM =>
    simp only [target, List.length_singleton] at h
    obtain rfl : o = 0 := by omega
    simp only [target, branes, source, arcs, span, List.length_zip, List.length_tail,
      List.getElem_rotate, List.length_rotate, List.getElem_singleton, List.head_eq_getElem,
      List.getLast_eq_getElem]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
      rw [show min M.length (M.length - 1) + 0 + 1 = M.length by omega, Nat.mod_self]
    · dsimp only; congr 1
      rw [show min M.length (M.length - 1) + 0 + M.length - 1 = (M.length - 2) + M.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show M.length - 2 < M.length by omega),
        Nat.mod_eq_of_lt (show M.length - 2 + 1 < M.length by omega)]
      omega
  | unit a =>
    simp [target] at h
    subst h
    simp [target, branes, source]
  | pairing a b => simp [target] at h
  | copairing a b =>
    simp [target] at h
    interval_cases o <;> simp [target, branes, source]

/-- The cell of a disc: the disc, its outgoing and its incoming boundaries. -/
def cell (g : Disc L) : CellList (openBoundary g.source) (openBoundary g.target) :=
  .disc (g.branes.zipIdx.map fun p => (p.2, some p.1)) ::
    ((List.finRange (openBoundary g.target).numOpen).map fun o =>
      .openOut o (g.source.length + o.val)) ++
      (List.finRange (openBoundary g.source).numOpen).map fun i => .openIn i i.val

/-- The cell of a disc has the degree of the disc. -/
theorem degree_cell (g : Disc L) (d : ℤ) : g.cell.degree d = g.deg d := by
  simp only [cell, CellList.degree, List.cons_append, List.map_cons, List.map_append,
    List.map_map, List.sum_cons, List.sum_append]
  cases g <;>
    simp [Function.comp_def, CellItem.degree, CellItem.cellDim, CellItem.detCount, branes, source,
      target, deg, openBoundary]
  all_goals omega

/-- The cell of a disc is a surface. -/
theorem isNodal_cell (g : Disc L) : g.cell.IsNodal := by
  have hlen := g.length_branes
  have hword : g.cell.flatMap CellItem.word = g.branes.zipIdx.map fun p => (p.2, some p.1) := by
    simp [cell, CellItem.word, List.flatMap_map]
  have hfst : (g.branes.zipIdx.map fun p => ((p.2 : ℕ), some p.1)).map Prod.fst =
      List.range g.branes.length := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp
  have hn : g.cell.slots.Nodup := by
    rw [CellList.slots, hword, hfst]; exact List.nodup_range
  have hnw : (g.cell.map fun x => x.word.map Prod.fst).flatten.Nodup :=
    CellList.slots_eq_flatten g.cell ▸ hn
  have hafter : ∀ i (hi : i < g.branes.length), g.cell.labelAfter i = some g.branes[i] :=
    fun i hi => by
    have hp : (i, some g.branes[i]) ∈ g.cell.flatMap CellItem.word := by
      rw [hword]
      exact List.mem_map.2 ⟨(g.branes[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl⟩
    rw [CellList.labelAfter, lookup_eq_some_of_mem hn hp]
    rfl
  have hnext : ∀ i < g.branes.length, g.cell.next i = (i + 1) % g.branes.length := fun i hi => by
    rw [CellList.next_eq, prod_formPerm_apply_of_mem hnw
      (w := List.range g.branes.length) (by simp [cell, CellItem.word, hfst]) (by simpa using hi)]
    have := List.formPerm_apply_getElem (List.range g.branes.length) List.nodup_range i
      (by simpa using hi)
    simpa using this
  have hbefore : ∀ i, ∀ hi : i < g.branes.length, g.cell.labelBefore i =
      some (g.branes[(i + g.branes.length - 1) % g.branes.length]'(Nat.mod_lt _ (by omega))) :=
    fun i hi => by
    have hj : (i + g.branes.length - 1) % g.branes.length < g.branes.length :=
      Nat.mod_lt _ (by omega)
    have h := hnext _ hj
    rw [Nat.mod_add_mod, show i + g.branes.length - 1 + 1 = i + g.branes.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h
    rw [← hafter _ hj]
    conv_lhs => rw [← h]
    exact CellList.labelBefore_next _
  refine ⟨hn, ?_, by
        simp [cell, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
          CellItem.annulusIndex, Function.comp_def]
        exact rfl, by
        simp [cell, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
          CellItem.closedInIndex, Function.comp_def]
        exact rfl, by
        simp [cell, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
          CellItem.openInIndex, Function.comp_def, List.filterMap_eq_map'], by
        simp [cell, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
          CellItem.openOutIndex, Function.comp_def, List.filterMap_eq_map'], ?_, fun c => c.elim0,
    fun a b h => by simp [cell] at h, fun i a h => ?_, fun o a h => ?_, fun c => c.elim0,
    fun a ha hnone => ?_, fun a ha => by
        simp [cell, CellList.closedInSlots, CellItem.closedInIndex] at ha
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩, h⟩ := ha <;> simp at h⟩
  · rw [CellList.slots, hword, hfst, hlen, List.range_add]
    simp only [cell, List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
      CellItem.ends, List.nil_append, ← List.map_eq_flatMap]
    refine List.perm_append_comm.trans (List.Perm.of_eq (congrArg₂ (· ++ ·) ?_ ?_))
    · refine List.ext_getElem (by simp; rfl) fun i h₁ h₂ => ?_
      simp
    · refine List.ext_getElem (by simp; rfl) fun i h₁ h₂ => ?_
      simp
  · intro w hw
    simp [cell] at hw
    subst hw
    intro he
    simp at he
    cases g <;> simp [branes] at he
    subst he
    rename_i h
    simp at h
  · simp [cell] at h
    subst h
    have hi : i.val < g.source.length := i.isLt
    rw [hafter _ (by omega), hbefore _ (by omega)]
    exact ⟨congrArg (some ·.1) (g.source_getElem _ hi).symm,
      congrArg (some ·.2) (g.source_getElem _ hi).symm⟩
  · simp [cell] at h
    subst h
    have ho : o.val < g.target.length := o.isLt
    rw [hafter _ (by omega), hbefore _ (by omega)]
    exact ⟨congrArg (some ·.2) (g.target_getElem _ ho).symm,
      congrArg (some ·.1) (g.target_getElem _ ho).symm⟩
  · rw [CellList.slots, hword, hfst] at ha
    rw [hafter a (List.mem_range.1 ha)] at hnone
    simp at hnone

/-- The cell of a disc beside the strips of further intervals. -/
def cellBeside (α : List (L × L)) (g : Disc L) :
    CellList (openBoundary (α ++ g.source)) (openBoundary (α ++ g.target)) :=
  ((CellList.relabelling (openBoundary α) (openBoundary α) (Equiv.refl _)
      (Equiv.refl _)).disjointUnion g.cell).reindex (appendIso α g.source) (appendIso α g.target)

/-- The cell of a disc beside intervals is a surface. -/
theorem isNodal_cellBeside (α : List (L × L)) (g : Disc L) :
    (g.cellBeside α).IsNodal :=
  ((CellList.isNodal_relabelling _ _ _ _ (fun _ => rfl) fun _ => rfl).disjointUnion
    g.isNodal_cell).reindex _ _

/-- The cell of a disc beside intervals has the degree of the disc. -/
theorem degree_cellBeside (α : List (L × L)) (g : Disc L) (d : ℤ) :
    (g.cellBeside α).degree d = g.deg d := by
  rw [cellBeside, CellList.degree_reindex, CellList.degree_disjointUnion,
    CellList.degree_relabelling, g.degree_cell, zero_add]

/-- The sign that relates an operation to its cell: `(-1)^k` for the operation on `k` intervals,
`1` for the other discs. -/
def weight : Disc L → ℤ
  | mult M _ => ((((M.length - 1 : ℕ) : ℤ)).negOnePow : ℤ)
  | _ => 1

end Disc

end ChainFactorization
