/-
The hexagon cut by three diagonals from one vertex, and a diagonal exchange in it.
-/
import Canon.Lemmas.FareySet.Polygon

/-!
# The triangulated hexagon

The hexagon cut by the three diagonals from the vertex `0` is the smallest polygon in which a
diagonal is exchanged inside a square with two inner sides, one on either side of the diagonal:
the middle diagonal, from `0` to `3`, lies in the square `0 2 3 4`, whose sides `0 2` and `4 0`
are the two other diagonals.

## Main definitions and results

* `FareySet.Polygon.hexagon b`: the hexagon with the sides of indices `0` to `5` and the
  diagonals `0 2` and `0 4` of indices `6` and `8`; the diagonal of index `7` is `0 3` if `b` is
  true and `2 4` if `b` is false.
* `FareySet.Polygon.hexagon_isFlip`: the two triangulations differ by a diagonal exchange in `7`.
* `FareySet.Polygon.hexagon_adjacency_six_seven`, `FareySet.Polygon.hexagon_adjacency_eight_seven`:
  the adjacency numbers of the two outer diagonals with the middle one are `1` and `-1`.
* `FareySet.Polygon.hexagon_forall_exists_sbtw_iff`: the edges with a vertex on each of their
  two sides are the three diagonals.
-/

namespace FareySet

namespace Polygon

open IdealTriangulation

attribute [local instance] sbtwDecidable

/-- The labelling of a triangulated hexagon: the side from `k` to `k + 1` has index `k`, the
diagonals from `0` to `2` and from `0` to `4` have the indices `6` and `8`, and the index `7`
is that of the diagonal from `0` to `3` if `b` is true, from `2` to `4` if `b` is false. -/
def hexagonLabel (b : Bool) (x y : Fin 6) : Option (Fin 9) :=
  if y = x + 1 then some (Fin.castLE (by decide) x)
  else if x = y + 1 then some (Fin.castLE (by decide) y)
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then some 6
  else if (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) then some 8
  else if b then (if (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) then some 7 else none)
  else if (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) then some 7
  else none

/-- The hexagon cut by three diagonals: six cusps, the trivial group, the six sides with the
indices `0` to `5`, the diagonals from `0` to `2` and from `0` to `4` with the indices `6` and
`8`, and a third diagonal of index `7`, from `0` to `3` if `b` is true and from `2` to `4` if
`b` is false. -/
noncomputable def hexagon (b : Bool) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9) :=
  ofPolygon 6 (hexagonLabel b) (by revert b; decide) (by revert b; decide)
    (by revert b; decide) (by revert b; decide) (by revert b; decide)
    (by revert b; decide) ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The indices of the pairs of vertices of the hexagon. -/
theorem hexagon_label (b : Bool) (x y : Fin 6) :
    (hexagon b).label s(x, y) = hexagonLabel b x y :=
  rfl

/-- A diagonal exchange in the hexagon: exchanging the diagonal from `0` to `3`, of index `7`,
gives the triangulation with the diagonal from `2` to `4`. -/
theorem hexagon_isFlip : (hexagon true).IsFlip (hexagon false) 7 := by
  refine isFlip_of_label (a := 0) (b := 3) ?_ ?_
  · rw [hexagon_label, hexagon_label]
    decide
  · intro c d j hj
    rw [hexagon_label, hexagon_label]
    revert c d j
    decide

/-- In the hexagon cut by the three diagonals from the vertex `0`, the diagonal `6`, from `0` to
`2`, comes before the middle diagonal `7` counterclockwise around `0`: `σ 6 7 = 1`. -/
theorem hexagon_adjacency_six_seven : (hexagon true).adjacency 6 7 = 1 := by
  rw [adjacency, cornerCount_eq_card, cornerCount_eq_card]
  decide

/-- In the hexagon cut by the three diagonals from the vertex `0`, the diagonal `8`, from `0` to
`4`, comes after the middle diagonal `7` counterclockwise around `0`: `σ 8 7 = -1`. -/
theorem hexagon_adjacency_eight_seven : (hexagon true).adjacency 8 7 = -1 := by
  rw [adjacency, cornerCount_eq_card, cornerCount_eq_card]
  decide

/-- In a hexagon cut by three diagonals, the edges with a vertex on each of their two sides are
the three diagonals. -/
theorem hexagon_forall_exists_sbtw_iff (b : Bool) (i : Fin 9) :
    (∀ x y : Fin 6, (hexagon b).label s(x, y) = some i → ∃ c : Fin 6, sbtw x c y) ↔
      i = 6 ∨ i = 7 ∨ i = 8 := by
  simp only [hexagon_label]
  revert b i
  decide

end Polygon

end FareySet
