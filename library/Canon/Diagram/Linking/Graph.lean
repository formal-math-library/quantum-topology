/-
The linking matrix of a plane diagram of a link together with a graph.
-/
import Canon.Diagram.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The linking matrix of a link together with a graph

Let `L` be a link and `T` a graph in space, disjoint from each other and with directed edges.  The
edges of `L ∪ T` are the components of `L` and the edges of `T`.  A regular planar projection of
`L ∪ T` is recorded here by a code, which extends the code `Diagram.PD` of a link diagram: besides
the four ends of strands at each crossing it has the ends of the edges of `T` at its vertices.  The
linking matrix of the projection has a row and a column for every edge of `L ∪ T`.

## Main definitions

* `FurtherTheory.GraphPD ι`: the code of a regular planar projection of a link together with a
  graph, whose edges are directed and named by the elements of `ι`.
* `FurtherTheory.GraphPD.linkingMatrix`: the linking matrix of all the edges.

An oriented link diagram is the case of the empty graph (`FurtherTheory.GraphPD.ofLink` in
`Canon/Diagram/Linking.lean`), and there this matrix is the linking matrix of the diagram,
`Diagram.PD.linkingMatrix`.
-/

namespace FurtherTheory

namespace GraphPD

/-- The darts of a projection with `n` crossings and `t` ends of edges at the vertices of the graph:
the four ends `(c, 0)`, `(c, 1)`, `(c, 2)`, `(c, 3)` of strands at each crossing `c`, and the ends
of edges at the vertices. -/
abbrev Dart (n t : ℕ) : Type := (Fin n × ZMod 4) ⊕ Fin t

/-- Straight passage across a crossing: each of the four ends at a crossing goes to the opposite
one.  An edge does not go on across a vertex of the graph, so the ends at the vertices stay. -/
def across {n t : ℕ} : Dart n t → Dart n t :=
  Sum.map (fun x => (x.1, x.2 + 2)) id

/-- A finite graph, with the turn `rot` from each dart to the next one counterclockwise at the same
vertex and the passage `arc` to the other end of its edge, is drawn in the plane.  This is Euler's
formula `V + F = E + 2 C`: `V` is the number of vertices, the cycles of `rot`; `F` the number of
faces, the cycles of `arc` followed by `rot`; `E` the number of edges, the cycles of `arc`; and `C`
the number of connected pieces, the piece of a dart being found by starting from it and taking as
many steps as there are darts. -/
def IsPlanar {D : Type*} [Fintype D] [DecidableEq D] (rot arc : Equiv.Perm D) : Prop :=
  Diagram.numCycles rot + Diagram.numCycles (rot * arc) =
    Diagram.numCycles arc + 2 * (Finset.univ.image fun d =>
      (fun S : Finset D => S ∪ (S.image rot ∪ S.image arc))^[Fintype.card D] {d}).card

instance {D : Type*} [Fintype D] [DecidableEq D] (rot arc : Equiv.Perm D) :
    Decidable (IsPlanar rot arc) :=
  inferInstanceAs (Decidable (_ = _))

end GraphPD

/-- A regular planar projection of a link `L` together with a graph `T`, disjoint from each other
and with directed edges, in combinatorial terms.  The elements of the finite type `ι` name the edges
of `L ∪ T`: the components of `L` and the edges of `T`.

The darts are the four ends `(c, 0)`, …, `(c, 3)` of strands at each crossing `c`, listed
counterclockwise, with `(c, 0)`, `(c, 2)` on one strand and `(c, 1)`, `(c, 3)` on the other, and the
ends of the edges of `T` at its vertices.  The permutation `turn` takes an end at a vertex to the
next one counterclockwise, so that its cycles are the vertices; a vertex may have any valence, and a
vertex without edges leaves no trace.  The arcs between crossings and vertices join the darts in
pairs, without meeting each other.  At each crossing `oddOver` tells which strand is the upper one.
The edge `edge d` on which a dart `d` lies goes on straight across the crossings and stops at the
vertices; an element of `ι` on which no dart lies is a component of `L` without crossings.

See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: the projection is given by its code, up to isotopy of the sphere and the places of its pieces, as a link diagram is by `Diagram.PD`; planarity is Euler's formula for the crossings and vertices together. -/
structure GraphPD (ι : Type*) [Finite ι] where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The number of ends of edges at the vertices of the graph. -/
  numTips : ℕ
  /-- The next end counterclockwise at the same vertex of the graph. -/
  turn : Equiv.Perm (Fin numTips)
  /-- The other end of the same arc. -/
  arc : Equiv.Perm (GraphPD.Dart numCrossings numTips)
  /-- Following an arc from its second end returns to its first end. -/
  arc_arc : ∀ d, arc (arc d) = d
  /-- The arcs are drawn in the plane. -/
  planar : GraphPD.IsPlanar (Equiv.sumCongr (Diagram.quarterTurn numCrossings) turn) arc
  /-- Whether the strand through the ends `1` and `3` of a crossing is the upper one. -/
  oddOver : Fin numCrossings → Bool
  /-- Whether the edge is directed away from the crossing, or from the vertex, at this dart. -/
  out : GraphPD.Dart numCrossings numTips → Bool
  /-- An arc is directed away from exactly one of its two ends. -/
  out_arc : ∀ d, out (arc d) = !out d
  /-- An edge leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ c i, out (Sum.inl (c, i + 2)) = !out (Sum.inl (c, i))
  /-- The edge of the link with the graph on which a dart lies. -/
  edge : GraphPD.Dart numCrossings numTips → ι
  /-- Two darts lie on one edge when arcs and straight passages across crossings join them. -/
  edge_eq_iff : ∀ d e, edge d = edge e ↔
    Relation.EqvGen (fun x y => y = arc x ∨ y = GraphPD.across x) d e

namespace GraphPD

variable {ι : Type*} [Finite ι]

/-- The upper edge at a crossing. -/
def upper (G : GraphPD ι) (c : Fin G.numCrossings) : ι :=
  G.edge (Sum.inl (c, if G.oddOver c then 1 else 0))

/-- The lower edge at a crossing. -/
def lower (G : GraphPD ι) (c : Fin G.numCrossings) : ι :=
  G.edge (Sum.inl (c, if G.oddOver c then 0 else 1))

/-- The sign of a crossing: `1` when the direction of the lower strand is obtained from that of the
upper strand by a counterclockwise quarter turn, and `-1` when it is the opposite direction. -/
def sign (G : GraphPD ι) (c : Fin G.numCrossings) : ℤ :=
  if (G.out (Sum.inl (c, 0)) == G.out (Sum.inl (c, 1))) != G.oddOver c then 1 else -1

/-- The linking matrix of a regular planar projection of a link together with a graph.  It has a row
and a column for every edge, that is for every component of the link and every edge of the graph,
and the entry in the row of `i` and the column of `j` is the algebraic number of the crossings
between the two at which `j` is above `i`.  The matrix depends on the projection.

The elements of `ι` are these edges and nothing else: one on which no dart lies is a component of
the link drawn as a circle without crossings, so its row and column are zero.

For a link alone it is the linking matrix `Diagram.PD.linkingMatrix` of the link diagram.

See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: `ι` is the set of edges: an element without darts is a link component without crossings; a crossing counts `1` when the upper edge turns counterclockwise onto the lower one, directions taken into account, and `-1` otherwise; a diagonal entry counts the crossings of an edge with itself, each once. -/
def linkingMatrix [DecidableEq ι] (G : GraphPD ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ∑ c with G.upper c = j ∧ G.lower c = i, G.sign c

end GraphPD

end FurtherTheory
