import Canon.FactorizationHomology.IteratedAlgebra
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# A grid of boxes is a grid of intervals and a grid of boxes of one dimension less

A grid of boxes in the standard `(d + 1)`-cube is the pair of its intervals in the first
direction and its grid in the other directions.  The cells are the pairs of cells, the first
being the more significant one.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitGrid d`: the functor to pairs of grids.
* `FieldTheoryResults.DefectTriple.isEquivalence_gridSplitMap`: on nerves it is an equivalence.
* `FieldTheoryResults.DefectTriple.cells_map_eq_some_iff`: the cells of a morphism are those of its two
  components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- The intervals of a grid in the first direction. -/
def headGrid (g : CubeGrid.{u} (d + 1)) : CubeGrid.{u} 1 :=
  ⟨⟨(DeltaN.toOverZero.{u} 1).obj (DeltaN.of fun _ => g.shape 0), fun _ => g.lo 0, fun _ => g.hi 0⟩,
    fun _ l => g.2.1 0 l, fun _ l l' h => g.2.2 0 l l' h⟩

/-- The grid in all directions but the first. -/
def tailGrid (g : CubeGrid.{u} (d + 1)) : CubeGrid.{u} d :=
  ⟨⟨(DeltaN.toOverZero.{u} d).obj (DeltaN.of fun k => g.shape k.succ), fun k => g.lo k.succ,
      fun k => g.hi k.succ⟩,
    fun k l => g.2.1 k.succ l, fun k l l' h => g.2.2 k.succ l l' h⟩

variable (d) in
/-- A grid as its intervals in the first direction and its grid in the other directions. -/
def splitGrid : CubeGrid.{u} (d + 1) ⥤ CubeGrid.{u} 1 × CubeGrid.{u} d where
  obj g := (headGrid g, tailGrid g)
  map {g g'} f :=
    (⟨(DeltaN.toOverZero.{u} 1).map (X := DeltaN.of fun _ => g'.shape 0)
        (Y := DeltaN.of fun _ => g.shape 0) (fun _ => f.1.left 0),
      fun _ l l' h => f.2 0 l l' h⟩,
    ⟨(DeltaN.toOverZero.{u} d).map (X := DeltaN.of fun k => g'.shape k.succ)
        (Y := DeltaN.of fun k => g.shape k.succ) (fun k => f.1.left k.succ),
      fun k l l' h => f.2 k.succ l l' h⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grid with given intervals in the first direction and a given grid in the others. -/
def joinGrid (g : CubeGrid.{u} 1) (h : CubeGrid.{u} d) : CubeGrid.{u} (d + 1) :=
  ⟨⟨(DeltaN.toOverZero.{u} (d + 1)).obj (DeltaN.of (Fin.cases (g.shape 0) h.shape)),
      Fin.cases (g.lo 0) h.lo, Fin.cases (g.hi 0) h.hi⟩,
    Fin.cases (fun l => g.2.1 0 l) fun k l => h.2.1 k l,
    Fin.cases (fun l l' hl => g.2.2 0 l l' hl) fun k l l' hl => h.2.2 k l l' hl⟩

/-- Two grids with one shape and the same intervals are isomorphic. -/
def gridIso {n : ℕ} {g g' : CubeGrid.{u} n} (f : ∀ k, g'.shape k ⟶ g.shape k)
    (f' : ∀ k, g.shape k ⟶ g'.shape k) (h : ∀ k, f k ≫ f' k = 𝟙 _) (h' : ∀ k, f' k ≫ f k = 𝟙 _)
    (hf : ∀ k l l', HigherCat.cutIndex (f k).toOrderHom l.succ = l'.succ →
      g'.lo k l' ≤ g.lo k l ∧ g.hi k l ≤ g'.hi k l')
    (hf' : ∀ k l l', HigherCat.cutIndex (f' k).toOrderHom l.succ = l'.succ →
      g.lo k l' ≤ g'.lo k l ∧ g'.hi k l ≤ g.hi k l') : g ≅ g' where
  hom := ⟨Over.homMk f (DeltaN.hom_zero_ext _ _), hf⟩
  inv := ⟨Over.homMk f' (DeltaN.hom_zero_ext _ _), hf'⟩
  hom_inv_id := Subtype.ext (Over.OverMorphism.ext (funext h'))
  inv_hom_id := Subtype.ext (Over.OverMorphism.ext (funext h))

instance faithful_splitGrid : (splitGrid.{u} d).Faithful where
  map_injective {g g'} f f' h := by
    refine Subtype.ext (Over.OverMorphism.ext (funext fun k => ?_))
    cases k using Fin.cases with
    | zero => exact congrArg (fun p => p.1.1.left 0) h
    | succ k => exact congrArg (fun p => p.2.1.left k) h

instance full_splitGrid : (splitGrid.{u} d).Full where
  map_surjective {g g'} p :=
    ⟨⟨Over.homMk (Fin.cases (p.1.1.left 0) fun k => p.2.1.left k) (DeltaN.hom_zero_ext _ _),
      Fin.cases (fun l l' h => p.1.2 0 l l' h) fun k l l' h => p.2.2 k l l' h⟩,
      Prod.ext (Subtype.ext (Over.OverMorphism.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl))) (Subtype.ext (Over.OverMorphism.ext (funext fun _ => rfl)))⟩

instance essSurj_splitGrid : (splitGrid.{u} d).EssSurj where
  mem_essImage := fun p => ⟨joinGrid p.1 p.2, ⟨Iso.prod
    (gridIso (g := headGrid (joinGrid p.1 p.2)) (g' := p.1)
      (fun k => match k with | 0 => 𝟙 (p.1.shape 0)) (fun k => match k with | 0 => 𝟙 (p.1.shape 0))
      (fun k => match k with | 0 => Category.id_comp _)
      (fun k => match k with | 0 => Category.id_comp _)
      (fun k l l' h => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        obtain rfl : l = l' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
        exact ⟨le_rfl, le_rfl⟩)
      (fun k l l' h => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        obtain rfl : l = l' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
        exact ⟨le_rfl, le_rfl⟩))
    (gridIso (g := tailGrid (joinGrid p.1 p.2)) (g' := p.2)
      (fun k => 𝟙 (p.2.shape k)) (fun k => 𝟙 (p.2.shape k))
      (fun _ => Category.id_comp _) (fun _ => Category.id_comp _)
      (fun k l l' h => by
        obtain rfl : l = l' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
        exact ⟨le_rfl, le_rfl⟩)
      (fun k l l' h => by
        obtain rfl : l = l' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
        exact ⟨le_rfl, le_rfl⟩))⟩⟩

variable (d) in
/-- A chain of grids as the pair of its two chains. -/
def gridSplitMap : nerve (CubeGrid.{u} (d + 1)) ⟶ nerve (CubeGrid.{u} 1) ⊗ nerve (CubeGrid.{u} d) :=
  nerveMap (splitGrid d) ≫ (nerveProdIso _ _).hom

/-- Splitting chains of grids is an equivalence. -/
theorem isEquivalence_gridSplitMap : IsEquivalence (gridSplitMap.{u} d) := by
  have : (splitGrid.{u} d).IsEquivalence := { }
  exact (CoherentNerve.isEquivalence_nerveMap (splitGrid.{u} d).asEquivalence).comp
    (isEquivalence_of_isIso (nerveProdIso (CubeGrid.{u} 1) (CubeGrid.{u} d)).hom)

/-- The number of a cell is that of its first coordinate times the number of cells of the other
directions plus the number of the cell of the other coordinates there. -/
theorem cellEquiv_split {n : ℕ} (I : Fin (n + 1) → SimplexCategory) (c : DeltaN.Cell I) :
    (DeltaN.cellEquiv I c : ℕ) =
      DeltaN.cellEquiv (fun k => I k.succ) (fun k => c k.succ) +
        DeltaN.numCells (fun k => I k.succ) * c 0 := by
  rw [DeltaN.cellEquiv_val, DeltaN.cellEquiv_val, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    have hj := j.isLt
    have hi := i.isLt
    exact Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ,
      Fin.val_castSucc] at hj ⊢; omega)
  · rw [Fin.rev_last, mul_comm]
    congr 1
    rw [DeltaN.numCells, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    have hj := j.isLt
    exact Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, Fin.val_succ,
      Fin.val_last] at hj ⊢; omega)

/-- The cells of a grid are the pairs of an interval and a cell of the other directions. -/
theorem numCells_split (g : CubeGrid.{u} (d + 1)) :
    DeltaN.numCells g.shape = DeltaN.numCells (headGrid g).shape *
      DeltaN.numCells (tailGrid g).shape := by
  change (∏ k, (g.shape k).len) =
    (∏ _ : Fin 1, (g.shape 0).len) * ∏ k : Fin d, (g.shape k.succ).len
  rw [Fin.prod_univ_succ, Fin.prod_univ_one]

/-- A cell as the pair of its interval and its cell in the other directions. -/
def cellPair (g : CubeGrid.{u} (d + 1)) :
    Fin (DeltaN.numCells g.shape) ≃
      Fin (DeltaN.numCells (headGrid g).shape) × Fin (DeltaN.numCells (tailGrid g).shape) :=
  (finCongr (numCells_split g)).trans finProdFinEquiv.symm

/-- The pair of a cell is given by its coordinates. -/
theorem cellPair_cellEquiv (g : CubeGrid.{u} (d + 1)) (c : DeltaN.Cell g.shape) :
    cellPair g (DeltaN.cellEquiv g.shape c) =
      (DeltaN.cellEquiv (headGrid g).shape (fun _ => c 0),
        DeltaN.cellEquiv (tailGrid g).shape (fun k => c k.succ)) := by
  refine finProdFinEquiv.symm_apply_eq.2 (Fin.ext ?_)
  refine (cellEquiv_split g.shape c).trans ?_
  exact congrArg (fun t => (DeltaN.cellEquiv (tailGrid g).shape fun k => c k.succ : ℕ) +
    DeltaN.numCells (tailGrid g).shape * t)
    (DeltaN.cellEquiv_one (headGrid g).shape fun _ => c 0).symm

/-- A cell goes to a cell exactly when both components go to the components. -/
theorem cells_map_eq_some_iff {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g')
    (i : Fin (DeltaN.numCells g.shape)) (i' : Fin (DeltaN.numCells g'.shape)) :
    Grid.cells.map f i = some i' ↔
      Grid.cells.map ((splitGrid d).map f).1 (cellPair g i).1 = some (cellPair g' i').1 ∧
        Grid.cells.map ((splitGrid d).map f).2 (cellPair g i).2 = some (cellPair g' i').2 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv g'.shape).surjective i'
  rw [cellPair_cellEquiv, cellPair_cellEquiv]
  refine (DeltaN.cut_map_eq_some_iff f.1.left c c').trans ?_
  refine Iff.trans ?_ (and_congr
    (DeltaN.cut_map_eq_some_iff ((splitGrid d).map f).1.1.left (fun _ => c 0) fun _ => c' 0).symm
    (DeltaN.cut_map_eq_some_iff ((splitGrid d).map f).2.1.left (fun k => c k.succ)
      fun k => c' k.succ).symm)
  exact ⟨fun h => ⟨fun _ => h 0, fun k => h k.succ⟩, fun h => Fin.cases (h.1 0) h.2⟩

/-- The box of a cell in the first direction. -/
theorem cellLo_head (g : CubeGrid.{u} (d + 1)) (i : Fin (DeltaN.numCells g.shape)) (k : Fin 1) :
    (headGrid g).cellLo (cellPair g i).1 k = g.cellLo i 0 ∧
      (headGrid g).cellHi (cellPair g i).1 k = g.cellHi i 0 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  rw [cellPair_cellEquiv]
  refine ⟨congrArg (g.lo 0) ?_, congrArg (g.hi 0) ?_⟩ <;>
    exact (congrFun (Equiv.symm_apply_apply _ _) k).trans
      (congrFun (Equiv.symm_apply_apply (DeltaN.cellEquiv g.shape) c) 0).symm

/-- The box of a cell in the other directions. -/
theorem cellLo_tail (g : CubeGrid.{u} (d + 1)) (i : Fin (DeltaN.numCells g.shape)) (k : Fin d) :
    (tailGrid g).cellLo (cellPair g i).2 k = g.cellLo i k.succ ∧
      (tailGrid g).cellHi (cellPair g i).2 k = g.cellHi i k.succ := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  rw [cellPair_cellEquiv]
  refine ⟨congrArg (g.lo k.succ) ?_, congrArg (g.hi k.succ) ?_⟩ <;>
    exact (congrFun (Equiv.symm_apply_apply _ _) k).trans
      (congrFun (Equiv.symm_apply_apply (DeltaN.cellEquiv g.shape) c) k.succ).symm

end FieldTheoryResults.DefectTriple

end
