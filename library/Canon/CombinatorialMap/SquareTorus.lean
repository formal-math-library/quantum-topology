import Canon.CombinatorialMap.Basic
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# The square lattice on the torus

The `L × L` square lattice with periodic boundary conditions, as a combinatorial map. The vertices
are the points `(x, y)` of `ZMod L × ZMod L`; the darts are the triples `(x, y, k)`: the end at the
vertex `(x, y)` of the edge that leaves it to the east (`k = 0`), north (`k = 1`), west (`k = 2`) or
south (`k = 3`).

## Main definitions

* `CombinatorialMapB.squareTorus`: the combinatorial map, for every `L ≥ 1`.
-/

namespace CombinatorialMapB

variable (L : ℕ)

/-- The rotation of the square lattice: the dart leaving a vertex in the direction `k` goes to the
dart leaving the same vertex in the next direction counterclockwise. -/
def squareTorusRot : Equiv.Perm (ZMod L × ZMod L × Fin 4) where
  toFun d := (d.1, d.2.1, d.2.2 + 1)
  invFun d := (d.1, d.2.1, d.2.2 + 3)
  left_inv d := by
    obtain ⟨x, y, k⟩ := d
    fin_cases k <;> rfl
  right_inv d := by
    obtain ⟨x, y, k⟩ := d
    fin_cases k <;> rfl

/-- The other end of the edge of a dart of the square lattice: the dart that leaves the
neighbouring vertex in the opposite direction. -/
def squareTorusFlipFun : ZMod L × ZMod L × Fin 4 → ZMod L × ZMod L × Fin 4
  | (x, y, 0) => (x + 1, y, 2)
  | (x, y, 1) => (x, y + 1, 3)
  | (x, y, 2) => (x - 1, y, 0)
  | (x, y, 3) => (x, y - 1, 1)

/-- Passing twice to the other end of an edge of the square lattice gives back the dart. -/
theorem squareTorusFlipFun_involutive : Function.Involutive (squareTorusFlipFun L) := by
  rintro ⟨x, y, k⟩
  fin_cases k <;> simp [squareTorusFlipFun]

/-- The flip of the square lattice, as a permutation of the darts. -/
def squareTorusFlip : Equiv.Perm (ZMod L × ZMod L × Fin 4) :=
  (squareTorusFlipFun_involutive L).toPerm _

/-- The edge of a dart of the square lattice, in the coordinates of the toric code. -/
def squareTorusEdge : ZMod L × ZMod L × Fin 4 → ZMod L × ZMod L × Fin 2
  | (x, y, 0) => (x, y, 0)
  | (x, y, 1) => (x, y, 1)
  | (x, y, 2) => (x - 1, y, 0)
  | (x, y, 3) => (x, y - 1, 1)

/-- The face to the left of a dart of the square lattice, named by its lower left corner. -/
def squareTorusFace : ZMod L × ZMod L × Fin 4 → ZMod L × ZMod L
  | (x, y, 0) => (x, y)
  | (x, y, 1) => (x - 1, y)
  | (x, y, 2) => (x - 1, y - 1)
  | (x, y, 3) => (x, y - 1)

/-- The four darts that have the face `p` on their left, in the order in which they follow each
other counterclockwise around `p`, starting with the dart along the bottom side: the `j`-th is the
translate of the dart `(0, 0, j)` whose face is `p`. -/
def squareTorusCorner (p : ZMod L × ZMod L) (j : Fin 4) : ZMod L × ZMod L × Fin 4 :=
  (p.1 - (squareTorusFace L (0, 0, j)).1, p.2 - (squareTorusFace L (0, 0, j)).2, j)

/-- Every dart is the dart of its own direction among the four darts around its face. -/
theorem squareTorusCorner_face (d : ZMod L × ZMod L × Fin 4) :
    squareTorusCorner L (squareTorusFace L d) d.2.2 = d := by
  obtain ⟨x, y, k⟩ := d
  fin_cases k <;> simp [squareTorusCorner, squareTorusFace]

/-- The four darts around a face have that face on their left. -/
theorem squareTorusFace_corner (p : ZMod L × ZMod L) (j : Fin 4) :
    squareTorusFace L (squareTorusCorner L p j) = p := by
  fin_cases j <;> simp [squareTorusCorner, squareTorusFace]

/-- The direction of the `j`-th dart around a face is `j`. -/
theorem squareTorusCorner_snd_snd (p : ZMod L × ZMod L) (j : Fin 4) :
    (squareTorusCorner L p j).2.2 = j := by
  fin_cases j <;> rfl

/-- Running along a dart around a face and turning left leads to the next dart around that
face. -/
theorem squareTorusRot_symm_flip_corner (p : ZMod L × ZMod L) (j : Fin 4) :
    (squareTorusRot L).symm (squareTorusFlip L (squareTorusCorner L p j)) =
      squareTorusCorner L p (j + 1) := by
  fin_cases j <;>
    simp [squareTorusCorner, squareTorusFace, squareTorusRot, squareTorusFlip, squareTorusFlipFun,
      Function.Involutive.toPerm]

/-- Iterating the rotation of the square lattice adds to the direction of a dart. -/
theorem squareTorusRot_iterate (n : ℕ) (x y : ZMod L) (k : Fin 4) :
    (squareTorusRot L)^[n] (x, y, k) = (x, y, k + n • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
    rfl

/-- Iterating the step along a face of the square lattice runs through the darts around that
face. -/
theorem squareTorusFaceStep_iterate (n : ℕ) (p : ZMod L × ZMod L) (j : Fin 4) :
    (fun d => (squareTorusRot L).symm (squareTorusFlip L d))^[n] (squareTorusCorner L p j) =
      squareTorusCorner L p (j + n • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
    exact squareTorusRot_symm_flip_corner L p _

/-- A direction is reached from another one by at most three quarter turns. -/
theorem exists_lt_four_add_nsmul (k k' : Fin 4) : ∃ n < 4, k + n • 1 = k' := by
  revert k k'
  decide

variable [NeZero L]

/-- The `L × L` square lattice on the torus as a combinatorial map, for `L ≥ 1`, the lattice of
the toric code, which has one qubit on each edge. The dart `(x, y, k)` is the end at the vertex
`(x, y)` of the edge leaving it to the east, north, west or south for `k = 0, 1, 2, 3`; the
rotation is `k ↦ k + 1`, and the flip sends a dart to the dart that leaves the neighbouring vertex
in the opposite direction. There are `L²` vertices, `2 L²` edges and `L²` faces: the edge
`(x, y, 0)` joins `(x, y)` to `(x + 1, y)`, the edge `(x, y, 1)` joins `(x, y)` to `(x, y + 1)`,
and the face `(x, y)` is the square with corners `(x, y)`, `(x + 1, y)`, `(x, y + 1)`,
`(x + 1, y + 1)`. For `L = 1` there is one vertex, two loops and one face; for `L = 2` each pair
of neighbouring vertices is joined by two edges.

See more: kitaev-anyons p.5
Convention: the lattice is periodic with period L in both directions, so it lies on the torus; vertices and faces are indexed by ZMod L × ZMod L, edges by their lower or left end and a direction, and the orientation makes east, north, west, south anticlockwise. -/
def squareTorus : CombinatorialMapB (ZMod L × ZMod L × Fin 4) (ZMod L × ZMod L)
    (ZMod L × ZMod L × Fin 2) (ZMod L × ZMod L) :=
  ofTables (squareTorusRot L) (squareTorusFlip L) (fun d => (d.1, d.2.1)) (squareTorusEdge L)
    (squareTorusFace L) 4
    (squareTorusFlipFun_involutive L)
    (by
      rintro ⟨x, y, k⟩
      fin_cases k <;> simp [squareTorusFlip, squareTorusFlipFun, Function.Involutive.toPerm])
    (fun v => ⟨(v.1, v.2, 0), rfl⟩)
    (by
      rintro ⟨x, y, i⟩
      fin_cases i
      · exact ⟨(x, y, 0), rfl⟩
      · exact ⟨(x, y, 1), rfl⟩)
    (fun p => ⟨squareTorusCorner L p 0, squareTorusFace_corner L p 0⟩)
    (fun _ => rfl)
    (by
      rintro ⟨x, y, k⟩ ⟨x', y', k'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨n, hn, h'⟩ := exists_lt_four_add_nsmul k k'
      exact ⟨n, hn, by rw [squareTorusRot_iterate, h']⟩)
    (by
      rintro ⟨x, y, k⟩ ⟨x', y', k'⟩
      fin_cases k <;> fin_cases k' <;>
        simp [squareTorusEdge, squareTorusFlip, squareTorusFlipFun, Function.Involutive.toPerm,
          eq_sub_iff_add_eq, eq_comm])
    (by
      intro d
      rw [← squareTorusCorner_face L d, squareTorusRot_symm_flip_corner, squareTorusFace_corner,
        squareTorusFace_corner])
    (by
      intro d d' h
      obtain ⟨n, hn, h'⟩ := exists_lt_four_add_nsmul d.2.2 d'.2.2
      refine ⟨n, hn, ?_⟩
      rw [← squareTorusCorner_face L d, squareTorusFaceStep_iterate, h', h,
        squareTorusCorner_face])

end CombinatorialMapB
