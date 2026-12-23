/-
The eleven exceptional mutation-finite quivers.
-/
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.List.Count

/-!
# The exceptional quivers

The eleven exceptional types of skew-symmetric matrices of finite mutation type: the Dynkin
types `E₆`, `E₇`, `E₈`, their affine and elliptic extensions, and the types `X₆` and `X₇` of
Derksen and Owen.  Each type is given by the diagram of its standard quivers; a quiver has the
type when it is an orientation of the diagram in which all triangles are oriented cycles.

## Main definitions

* `Cluster.ExceptionalType`: the eleven types.
* `Cluster.ExceptionalType.graph`: the diagram of a type, as a matrix of edge multiplicities.
* `Cluster.IsExceptionalQuiver t B`: the quiver of `B` is one of the standard quivers of type `t`.
-/

namespace Cluster

/-- The eleven exceptional types of mutation-finite quivers.

See more: fst-skew-symmetric-cluster p.3 -/
inductive ExceptionalType : Type
  /-- The Dynkin type `E₆`. -/
  | E₆
  /-- The Dynkin type `E₇`. -/
  | E₇
  /-- The Dynkin type `E₈`. -/
  | E₈
  /-- The affine type `Ẽ₆`. -/
  | affineE₆
  /-- The affine type `Ẽ₇`. -/
  | affineE₇
  /-- The affine type `Ẽ₈`. -/
  | affineE₈
  /-- The elliptic type `E₆^(1,1)`. -/
  | ellipticE₆
  /-- The elliptic type `E₇^(1,1)`. -/
  | ellipticE₇
  /-- The elliptic type `E₈^(1,1)`. -/
  | ellipticE₈
  /-- The type `X₆` of Derksen and Owen. -/
  | X₆
  /-- The type `X₇` of Derksen and Owen. -/
  | X₇
  deriving DecidableEq

namespace ExceptionalType

/-- The number of vertices of the quivers of a type. -/
def rank : ExceptionalType → ℕ
  | E₆ => 6 | E₇ => 7 | E₈ => 8
  | affineE₆ => 7 | affineE₇ => 8 | affineE₈ => 9
  | ellipticE₆ => 8 | ellipticE₇ => 9 | ellipticE₈ => 10
  | X₆ => 6 | _ => 7

/-- The edges of the diagram of a type on the vertices `0, 1, …`, each pair once and a double
edge twice.

* `E₆`, `E₇`, `E₈`: a path with one further vertex at its third vertex.
* `Ẽ₆`, `Ẽ₇`, `Ẽ₈`: stars with centre `0` and arms of lengths `2, 2, 2`; `1, 3, 3`; `1, 2, 5`.
* `E₆^(1,1)`, `E₇^(1,1)`, `E₈^(1,1)`: the same arms, the centre replaced by the two vertices
  `0, 1` of a double edge, both joined to the first vertex of every arm.
* `X₇`: three double edges, both ends of each joined to the centre `0`.
* `X₆`: two double edges, both ends of each joined to the centre `0`, and one further vertex
  joined to `0`. -/
def edges : ExceptionalType → List (ℕ × ℕ)
  | E₆ => [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
  | E₇ => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)]
  | E₈ => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]
  | affineE₆ => [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]
  | affineE₇ => [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]
  | affineE₈ => [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  | ellipticE₆ => [(0, 1), (0, 1), (0, 2), (1, 2), (2, 3), (0, 4), (1, 4), (4, 5),
      (0, 6), (1, 6), (6, 7)]
  | ellipticE₇ => [(0, 1), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (3, 4), (4, 5),
      (0, 6), (1, 6), (6, 7), (7, 8)]
  | ellipticE₈ => [(0, 1), (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (3, 4),
      (0, 5), (1, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
  | X₆ => [(1, 2), (1, 2), (3, 4), (3, 4), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
  | _ => [(1, 2), (1, 2), (3, 4), (3, 4), (5, 6), (5, 6),
      (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)]

/-- The diagram of an exceptional type, as the symmetric matrix of the numbers of edges between
its vertices.

See more: fst-skew-symmetric-cluster p.3
See more: fomin-shapiro-thurston-triangulated-surfaces p.46
Convention: the vertices are numbered `0, …, rank - 1`. -/
def graph (t : ExceptionalType) : Matrix (Fin t.rank) (Fin t.rank) ℕ :=
  Matrix.of fun i j => t.edges.count ((i : ℕ), (j : ℕ)) + t.edges.count ((j : ℕ), (i : ℕ))

end ExceptionalType

/-- The matrix `B` is a *standard exceptional quiver of type `t`*: after a relabelling `e` of
its vertices it is an orientation of the diagram of `t` in which every triangle is an oriented
cycle, that is, it is skew-symmetric, `|B i j|` is the number of edges between `e i` and `e j`,
and there are never arrows `i → j → k` together with `i → k`.

All the edges outside triangles are oriented arbitrarily.  The quivers *of type `t`* in the wide
sense are those mutation-equivalent to one of these.

See more: fst-skew-symmetric-cluster p.3
See more: fomin-shapiro-thurston-triangulated-surfaces p.46
Convention: the vertices may be relabelled; in the diagrams with a double edge only the two senses of a cyclically oriented triangle are allowed, and they differ by a relabelling. -/
def IsExceptionalQuiver {V : Type*} (t : ExceptionalType) (B : Matrix V V ℤ) : Prop :=
  ∃ e : V ≃ Fin t.rank,
    (∀ i j, B j i = -B i j ∧ |B i j| = t.graph (e i) (e j)) ∧
      ∀ i j k, 0 < B i j → 0 < B j k → ¬ 0 < B i k

end Cluster
