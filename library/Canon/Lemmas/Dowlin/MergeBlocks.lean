/-
Crossingless grids with turned blocks under the deletion of any set of blocks.
-/
import Canon.Lemmas.Dowlin.BlockGridDelete
import Canon.Lemmas.Dowlin.DesignedCrossingless
import Canon.Lemmas.Dowlin.DesignedWeights

/-!
# Deleting blocks one after the other

A grid with blocks and degrees of its cells is turned (`Dowlin.BlockGrid.IsTurned`) if the degrees
are crossingless, no block is on the first circles and every block turns.  This is kept by the
deletion of any of the blocks (`Dowlin.BlockGrid.IsTurned.delete`) and holds for the designed grid
with the marks of the oriented smoothing (`Grid.BraidGrid.isTurned_blockGrid`).  So every set of
blocks of the designed grid can be deleted, one by one, leaving a crossingless grid.
-/

open Grid

namespace Dowlin.BlockGrid

variable {A : Type*} [CommRing A] {n m : ℕ}

/-- The degrees are crossingless and every block, none on the first circles, turns. -/
structure IsTurned (G : BlockGrid A n m) (d : Fin n × Fin n → ℕ) : Prop where
  /-- The degrees are crossingless. -/
  crossingless : IsCrossingless d
  /-- No block is on the first circles. -/
  interior : G.IsInterior
  /-- Every block turns. -/
  turn : ∀ t, IsTurn d (predCircle (G.point t).1) (G.point t).1 (predCircle (G.point t).2)
    (G.point t).2

/-- **Deleting a block keeps a grid with blocks turned.** -/
theorem IsTurned.delete {G : BlockGrid A (n + 1) (m + 1)} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (h : G.IsTurned d) {a b : Fin n} {j : Fin (m + 1)} (hj : G.point j = (a.succ, b.succ))
    (hn : 2 ≤ n) : (G.delete hj h.interior hn).IsTurned (mergeDegree a b d) := by
  refine ⟨h.crossingless.mergeDegree ?_, isInterior_delete hj h.interior hn, fun i => ?_⟩
  · have := h.turn j
    rwa [hj, predCircle_succ, predCircle_succ] at this
  · have hA := apart hj h.interior i
    simp only [BlockGrid.delete, mergePoint, predCircle_predAbove hA.col,
      predCircle_predAbove hA.row]
    have hc := hA.col
    have hr := hA.row
    have hp1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by omega)
    have hp2 := val_predCircle (i := (G.point (j.succAbove i)).2) (by omega)
    refine (h.turn (j.succAbove i)).mergeDegree ?_ ?_ ?_ ?_ <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega

end Dowlin.BlockGrid

namespace Grid.BraidGrid

/-- **The designed grid with the marks of the oriented smoothing is turned.** -/
theorem isTurned_blockGrid {m : ℕ} (w : List (Fin (m - 1) × Bool)) (k : Type*) [Field k]
    (hm : 0 < m) :
    (blockGrid w k hm).IsTurned (diagram w (oriented w)).markDegree where
  crossingless := isCrossingless_markDegree w
  interior t := by
    have h1 := colE_val w t
    have h2 := rowN_val w t
    change 0 < (colE w t : ℕ) ∧ 0 < (rowN w t : ℕ)
    omega
  turn t := by
    change IsTurn _ (predCircle (colE w t)) (colE w t) (predCircle (rowN w t)) (rowN w t)
    rw [predCircle_colE, predCircle_rowN]
    exact isTurn_markDegree w _ t

end Grid.BraidGrid
