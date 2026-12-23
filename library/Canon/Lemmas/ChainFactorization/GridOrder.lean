import Canon.FactorizationHomology.Grid

/-!
# The order of the intervals of a grid

The cells of a grid in one direction are numbered from left to right, and a morphism of grids
respects this order where it is defined.

## Main results

* `ChainFactorization.cellHi_lt_cellLo`: the numbering is from left to right.
* `ChainFactorization.cellsFibre`: the cells sent to a given one, from left to right, with
  `cellsFibre_id` and `cellsFibre_comp`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat

noncomputable section

namespace ChainFactorization

variable {g g' g'' : CubeGrid.{w} 1}

/-- In one direction the number of a cell is its position. -/
theorem cellEquiv_val (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I) :
    (DeltaN.cellEquiv I c : ℕ) = c 0 := by
  simp [DeltaN.cellEquiv, finPiFinEquiv, Equiv.piCongrLeft']
  rfl

/-- The intervals of a grid are numbered from left to right. -/
theorem cellHi_lt_cellLo (g : CubeGrid.{w} 1) {i j : Fin (DeltaN.numCells g.shape)} (h : i < j) :
    g.cellHi i 0 < g.cellLo j 0 := by
  refine g.hi_lt_lo 0 ?_
  have hi := cellEquiv_val g.shape ((DeltaN.cellEquiv g.shape).symm i)
  have hj := cellEquiv_val g.shape ((DeltaN.cellEquiv g.shape).symm j)
  rw [Equiv.apply_symm_apply] at hi hj
  exact Fin.lt_def.2 (by omega)

/-- A morphism of grids respects the order of the intervals where it is defined. -/
theorem cells_monotone (f : g ⟶ g') {i j : Fin (DeltaN.numCells g.shape)} (h : i < j)
    {a b : Fin (DeltaN.numCells g'.shape)} (ha : Grid.cells.map f i = some a)
    (hb : Grid.cells.map f j = some b) : a ≤ b := by
  by_contra hab
  have h₀ := cellHi_lt_cellLo g' (not_le.1 hab)
  have h₁ := cellHi_lt_cellLo g h
  have h₂ := (Grid.le_of_cells f ha 0).1
  have h₃ := (Grid.le_of_cells f hb 0).2
  have h₄ := g.cellLo_lt_cellHi i 0
  have h₅ := g.cellLo_lt_cellHi j 0
  linarith

open Classical in
/-- The intervals of the first grid that a morphism sends to a given interval, from left to
right. -/
def cellsFibre (f : g ⟶ g') (a : Fin (DeltaN.numCells g'.shape)) :
    List (Fin (DeltaN.numCells g.shape)) :=
  (List.finRange (DeltaN.numCells g.shape)).filter fun i => decide (Grid.cells.map f i = some a)

/-- The intervals of a fibre are those sent to the given one. -/
theorem mem_cellsFibre (f : g ⟶ g') (i : Fin (DeltaN.numCells g.shape))
    (a : Fin (DeltaN.numCells g'.shape)) :
    i ∈ cellsFibre f a ↔ Grid.cells.map f i = some a := by
  simp [cellsFibre]

/-- A fibre is in increasing order. -/
theorem pairwise_cellsFibre (f : g ⟶ g') (a : Fin (DeltaN.numCells g'.shape)) :
    (cellsFibre f a).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- The fibres of the identity are the points. -/
theorem cellsFibre_id (g : CubeGrid.{w} 1) (a : Fin (DeltaN.numCells g.shape)) :
    cellsFibre (𝟙 g) a = [a] :=
  List.Pairwise.eq_of_mem_iff (pairwise_cellsFibre _ _) (List.pairwise_singleton _ _) fun i => by
    rw [mem_cellsFibre, Grid.cells.map_id, List.mem_singleton]
    exact Option.some_inj

/-- The fibres of a composite are the concatenations of the fibres. -/
theorem cellsFibre_comp (f : g ⟶ g') (f' : g' ⟶ g'') (c : Fin (DeltaN.numCells g''.shape)) :
    cellsFibre (f ≫ f') c = (cellsFibre f' c).flatMap (cellsFibre f) := by
  refine List.Pairwise.eq_of_mem_iff (pairwise_cellsFibre _ _) ?_ fun i => ?_
  · refine List.pairwise_flatMap.2 ⟨fun a _ => pairwise_cellsFibre f a,
      (pairwise_cellsFibre f' c).imp fun hab x hx y hy => ?_⟩
    rw [mem_cellsFibre] at hx hy
    rcases lt_trichotomy x y with h | h | h
    · exact h
    · subst h
      exact absurd (Option.some_inj.1 (hx.symm.trans hy)) hab.ne
    · exact absurd (cells_monotone f h hy hx) (not_le.2 hab)
  · rw [mem_cellsFibre, Grid.cells.map_comp, List.mem_flatMap]
    simp only [mem_cellsFibre]
    exact Option.bind_eq_some_iff.trans
      ⟨fun ⟨a, h₁, h₂⟩ => ⟨a, h₂, h₁⟩, fun ⟨a, h₁, h₂⟩ => ⟨a, h₂, h₁⟩⟩

end ChainFactorization
