/-
The strands at the vertices of the tetrahedra that split an octahedron.
-/
import Canon.KnotResurgence.OctahedralSplitting

/-!
# Strands of a split octahedron

The six ideal vertices of an octahedron are the strands of a truncated tetrahedron, and two that
are not opposite meet at exactly one corner.  The facts about the four tetrahedra round a diagonal
needed for the edges of an octahedral splitting are checked case by case.

## Main results

* `SpineCalculus.map_parameterIndex_fibre`: the angles of an octahedron at one of its edges.
* `SpineCalculus.exists_corner`: two strands that are not opposite meet at one corner.
-/

noncomputable section

open Finset FundamentalShadowLink TuraevViro

namespace SpineCalculus

/-- The first end of the diagonal `d`. -/
def diagonalEnd (d : Fin 3) : Fin 6 :=
  Fin.castLE (by decide) d

/-- The vertices of the `k`th tetrahedron round the diagonal `d`: its two ends and two neighbours
on the equator. -/
def row (d : Fin 3) (k : Fin 4) : Fin 4 → Fin 6 :=
  ![diagonalEnd d, diagonalEnd d + 3, equator (diagonalEnd d) k, equator (diagonalEnd d) (k + 1)]

/-- The two ends of the diagonal `d`. -/
def diagonal (d : Fin 3) : Finset (Fin 6) :=
  {diagonalEnd d, diagonalEnd d + 3}

/-- Two strands through the corner `i`. -/
def IsCornerPair (i : Fin 4) (S : Finset (Fin 6)) : Prop :=
  S.card = 2 ∧ S ⊆ strandsAt i

instance (i : Fin 4) (S : Finset (Fin 6)) : Decidable (IsCornerPair i S) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The vertices of a tetrahedron are four strands. -/
theorem row_injective : ∀ d k, Function.Injective (row d k) := by
  decide +kernel

/-- Only a tetrahedron and the next one have the last vertex of the first on the equator. -/
theorem eq_or_eq_succ_of_mem : ∀ d k k' m, row d k' m = row d k 3 → k' = k ∨ k' = k + 1 := by
  decide +kernel

/-- The vertices shared with the next tetrahedron. -/
theorem row_succ : ∀ d k, row d (k + 1) 0 = row d k 0 ∧ row d (k + 1) 1 = row d k 1 ∧
    row d (k + 1) 2 = row d k 3 := by
  decide +kernel

/-- Two different strands are opposite or meet at a corner. -/
theorem exists_corner : ∀ S : Finset (Fin 6), S.card = 2 →
    (∀ x ∈ S, x + 3 ∉ S) → ∃ i, IsCornerPair i S := by
  decide +kernel

/-- Two strands meet at only one corner. -/
theorem corner_unique : ∀ (i j : Fin 4) (S : Finset (Fin 6)), IsCornerPair i S →
    S ⊆ strandsAt j → j = i := by
  decide +kernel

/-- Strands at one corner are not opposite. -/
theorem add_three_notMem : ∀ (i : Fin 4), ∀ x ∈ strandsAt i, x + 3 ∉ strandsAt i := by
  decide +kernel

/-- The strands at a corner are told apart by the other corner. -/
theorem strandBetween_injective : ∀ i c c', c ≠ i → c' ≠ i →
    strandBetween i c = strandBetween i c' → c = c' := by
  decide +kernel

/-- Two vertices of a tetrahedron are the diagonal or are not opposite. -/
theorem eq_diagonal_or : ∀ d k (q : TetEdge), q.1.image (row d k) = diagonal d ∨
    ∀ x ∈ q.1.image (row d k), x + 3 ∉ q.1.image (row d k) := by
  decide +kernel

/-- The parameters with which a strand pair occurs in the octahedron: the diagonal in four
tetrahedra with the right angle, the other edges once with it or once with each other angle. -/
theorem map_parameterIndex_fibre : ∀ (d : Fin 3) (S : Finset (Fin 6)),
    let F : Multiset (Fin 3) := (univ.filter fun x : Fin 4 × TetEdge =>
      x.2.1.image (row d x.1) = S).val.map fun x => x.2.parameterIndex
    (S = diagonal d → F = {0, 0, 0, 0}) ∧
      (S.card = 2 → (∀ x ∈ S, x + 3 ∉ S) → F = {0} ∨ F = {1, 2}) := by
  decide +kernel

/-- The pairs of vertices of two tetrahedra with the same strands are in neighbouring ones, on
their common side, or are the diagonal. -/
theorem same_strands : ∀ d k k' (q q' : TetEdge),
    q.1.image (row d k) = q'.1.image (row d k') →
      k' = k ∧ q' = q ∨ k' = k + 1 ∧ 2 ∉ q.1 ∧ q'.1 = q.1.map (Equiv.swap 2 3).toEmbedding ∨
        k = k' + 1 ∧ 2 ∉ q'.1 ∧ q.1 = q'.1.map (Equiv.swap 2 3).toEmbedding ∨
        q.1 = {0, 1} ∧ q'.1 = {0, 1} := by
  decide +kernel

/-- Off the sides through the diagonal no edge is the diagonal. -/
theorem diagonal_notMem : ∀ d k (q : TetEdge) (m : Fin 4), m = 0 ∨ m = 1 → m ∉ q.1 →
    q.1.image (row d k) ≠ diagonal d := by
  decide +kernel

/-- Every corner pair is on the truncation triangle at its corner and on a hexagon. -/
theorem exists_sides : ∀ d i (S : Finset (Fin 6)), IsCornerPair i S →
    (∃ k m, ∃ q : TetEdge, (m = 0 ∨ m = 1) ∧ m ∉ q.1 ∧ q.1.image (row d k) = S ∧
      (univ.erase m).image (row d k) = strandsAt i) ∧
    ∃ k m, ∃ q : TetEdge, (m = 0 ∨ m = 1) ∧ m ∉ q.1 ∧ q.1.image (row d k) = S ∧
      ∀ j, (univ.erase m).image (row d k) ≠ strandsAt j := by
  decide +kernel

/-- Every corner has a truncation triangle and every tetrahedron a hexagon. -/
theorem exists_faces : (∀ d i, ∃ k m, (m = 0 ∨ m = 1) ∧
      (univ.erase m).image (row d k) = strandsAt i) ∧
    ∀ d k, ∃ m, (m = 0 ∨ m = 1) ∧ ∀ j, (univ.erase m).image (row d k) ≠ strandsAt j := by
  decide +kernel

end SpineCalculus

end
