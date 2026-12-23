import Canon.Jacobi.Diagram
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Jacobi diagrams on a skeleton

A uni-trivalent graph whose legs lie on oriented intervals, one for each *site*, and are listed
along them, as for string links. A skeleton with circles enters with a marked point on each
circle, at which it is cut. When presentations are compared, the sites get their kinds
(`Jacobi.SiteKind`) and the lists at a circle are taken up to rotation, which forgets the marked
point. The same presentations serve open and mixed diagrams, where a site is a colour of free legs
and the order of its list does not matter.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- The vertex at which a half-edge sits: a trivalent vertex or a leg. -/
def vertexOf : HalfEdge V L → V ⊕ L
  | Sum.inl (v, _) => Sum.inl v
  | Sum.inr l => Sum.inr l

/-- Two vertices are adjacent when an edge joins a half-edge of the first to one of the second. -/
def Adj (D : Diagram V L) (a b : V ⊕ L) : Prop :=
  ∃ x : HalfEdge V L, vertexOf x = a ∧ vertexOf (D.pair x) = b

/-- Two vertices are linked when a chain of edges joins them, that is, when they lie in the same
connected component of the graph. -/
def Linked (D : Diagram V L) : V ⊕ L → V ⊕ L → Prop :=
  Relation.ReflTransGen D.Adj

end Diagram

/-- A tangle Jacobi diagram on a skeleton of oriented intervals indexed by `S`, such as that of a
string link. The part of the diagram off the skeleton is a finite uni-trivalent graph with a
cyclic order of the half-edges at each trivalent vertex (`graph`). Its legs are the vertices of
the diagram on the skeleton: `legs s` lists those on the interval `s` in the order in which its
orientation meets them, and each leg is in exactly one list, once. Every trivalent vertex is
linked to a leg, so every component of the whole diagram contains an interval.

A diagram on a skeleton that also has circles is given by one of these: mark a point off the legs
on each circle and cut there. The equivalence `TangleDiagram.Equivalent` and the spaces
`TangleSpace k κ` are told which sites are circles, and they forget the marked points.

See more: cdm-vassiliev-book p.155, cdm-vassiliev-book p.158

Convention: string-link setting (p.158): X is oriented intervals indexed by any S, each read as its list of legs; ends do not enter; named vertices; slots 0,1,2 order a vertex off X; outside this setting a circle is read from a chosen start, cut there: which are circles is κ of `Equivalent`, forgetting starts. -/
structure TangleDiagram (S : Type) where
  /-- The trivalent vertices. -/
  V : Type
  /-- The univalent vertices (legs). -/
  L : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The graph: a perfect matching of the half-edges. -/
  graph : Diagram V L
  /-- The legs placed at each site, in order. -/
  legs : S → List L
  legs_nodup : ∀ s, (legs s).Nodup
  legs_disjoint : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)
  legs_cover : ∀ l, ∃ s, l ∈ legs s
  /-- Every trivalent vertex is joined to some leg by a chain of edges. -/
  linked_leg : ∀ v : V, ∃ l : L, graph.Linked (Sum.inl v) (Sum.inr l)

namespace TangleDiagram

variable {S : Type}

instance (D : TangleDiagram S) : Fintype D.V := D.fintypeV

instance (D : TangleDiagram S) : DecidableEq D.V := D.decEqV

instance (D : TangleDiagram S) : Fintype D.L := D.fintypeL

instance (D : TangleDiagram S) : DecidableEq D.L := D.decEqL

/-- The degree (order) of a diagram: half the number of its vertices, the trivalent vertices and
the legs. A leg on the skeleton is the vertex at which an edge of the graph meets it; the end
points of the intervals are not vertices of the diagram.

See more: cdm-vassiliev-book p.155, bar-natan-le-thurston-wheels p.7, cdm-vassiliev-book p.142

Convention: the vertices counted are the trivalent vertices and the legs, a leg on an interval of the skeleton being the point where an edge of the graph meets it; the end points of the skeleton are not counted. The number of vertices counted is even, so the half is exact. -/
def degree (D : TangleDiagram S) : ℕ :=
  (Fintype.card D.V + Fintype.card D.L) / 2

/-- The number of legs placed at the site `s`. -/
def numLegs (D : TangleDiagram S) (s : S) : ℕ :=
  (D.legs s).length

end TangleDiagram

end Jacobi
