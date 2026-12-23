/-
Lemmas only: the elements killing the edge cones of the designed grid.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxEdge
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedCrossing

/-!
# The killers of the edges of the designed grid

The element that kills the cone of an edge at a letter is the sum of the scalars of the two
segments of one strand through the crossing: the one leaving downwards and the one arriving from
above at a negative letter, the other two at a positive one.

## Main results

* `Grid.BraidGrid.otherProduct_add_designedBox`.
-/

open Finset FarFloer.KhovanovRank

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {R : Type*} [CommRing R] [CharP R 2]
  {y : Fin m → ℕ → R} (T : R) (hy : HeightRelations w y)

include hy in
/-- **The killer of an edge.** -/
theorem otherProduct_add_designedBox (t : Fin w.length) :
    (designedBox w y T).otherProduct t + (designedBox w y T).wt t 2 =
      if sgn w t then y (lo w t) t.val + y (hi w t) (t.val + 1)
      else y (lo w t) (t.val + 1) + y (hi w t) t.val := by
  classical
  set G := designedBox w y T
  set D := diagram w (crossings w)
  have hσ : G.crossingSlots (G.mid t) = 2 := if_pos ⟨t, rfl⟩
  rw [← G.potentialDerivative_slotWeight t hσ]
  have hW : ∀ c x, G.slotWeight G.crossingSlots (colIdx w c, rowIdx w x) =
      crossingWeight w y T c x := slotWeight_crossingSlots w T hy
  have h1 : ∀ p : Fin (size w) × Fin (size w), p.2 ≠ D.O p.1 → p.2 ≠ D.X p.1 →
      G.slotWeight G.crossingSlots p = 1 := by
    rintro ⟨i, j⟩ hi hj
    obtain ⟨c, rfl⟩ := (colIdx w).surjective i
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
    rw [diagram_O, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hi
    rw [diagram_X, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hj
    rw [hW, crossingWeight_of_ne w T hi hj]
  have hO : ∀ c, D.O (colIdx w c) = rowIdx w (rowO w c) := diagram_O w _
  have hX : ∀ c, D.X (colIdx w c) = rowIdx w (rowX w (crossings w) c) := diagram_X w _
  have hOs : ∀ x, D.O.symm (rowIdx w x) = colIdx w (colO w x) := fun x =>
    (Equiv.symm_apply_eq _).2 (by rw [hO, rowO_colO])
  have hXs : ∀ x, D.X.symm (rowIdx w x) = colIdx w (colX w (crossings w) x) := fun x =>
    (Equiv.symm_apply_eq _).2 (by rw [hX, rowX_colX])
  have hbase : (G.marks t).row 0 = rowIdx w (boxRow w t (boxBase w t)) :=
    (row_boxMarks w t 0).trans (by rw [zero_add])
  rw [hbase, show G.mid t = colIdx w (.exit t true) from rfl]
  cases hs : sgn w t
  · have hr : boxRow w t (boxBase w t) = rowO w (.exit t true) := by
      simp [boxBase, hs, boxRow, rowO, side]
    rw [hr, ← hO, potentialDerivative_O h1, CharTwo.sub_eq_add, hO, hXs, hX, hX, rowX_colX, hW,
      crossingWeight_colX, hW]
    have hc := crossingWeight_colX (y := y) w T (rowX w (crossings w) (.exit t true))
    rw [colX_rowX] at hc
    rw [hc]
    simp [rowO, rowX, side, hs, crossings, rowVar]
    linear_combination CharTwo.two_eq_zero (R := R) * T
  · have hr : boxRow w t (boxBase w t) = rowX w (crossings w) (.exit t true) := by
      simp [boxBase, hs, boxRow, rowX, crossings]
    rw [hr, ← hX, potentialDerivative_X h1, CharTwo.sub_eq_add, hX, hOs, hO, hO, rowO_colO, hW,
      crossingWeight_colO, hW]
    have hc := crossingWeight_colO (y := y) w T (rowO w (.exit t true))
    rw [colO_rowO] at hc
    rw [hc]
    simp [rowO, rowX, side, hs, crossings, rowVar]

end BraidGrid

end Grid
