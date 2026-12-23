/-
Labelled graphs with signed vertices, their faces and their Scharlemann cycles.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Labelled graphs

Two punctured spheres in a knot exterior meet in arcs.  These arcs are the edges of a graph on
each sphere, whose fat vertices are the capped boundary circles of that sphere.  The ends of the
edges at a vertex are labelled by the boundary circles of the other sphere, in their cyclic order
along the vertex, and a vertex is positive or negative according to the sense of that order.

An endpoint is a pair `(v, i)` of a vertex and a label.  The same pair names a corner: the one at
`v` between the labels `i` and `i + 1`.  The surface of the graph is recorded only through the
face of each corner.

## Main definitions

* `Knot.LabelledGraph V m`: a labelled graph with vertices `V` and labels `ZMod m`.
* `Knot.LabelledGraph.IsFaceMap`: an assignment of faces to corners that agrees along edges.
* `Knot.LabelledGraph.SameRegion`: two faces lie in one region of the surface cut along a set of
  edges.
* `Knot.LabelledGraph.CyclesSeparate`: every simple cycle separates the faces.
* `Knot.LabelledGraph.IsScharlemannCycle`: a cycle of edges with one pair of adjacent labels that
  bounds a face.
-/

namespace Knot

/-- A *labelled graph* with vertices `V` and `m` labels.  Each pair of a vertex and a label is the
endpoint of exactly one edge, and `partner` sends an endpoint to the other end of its edge.  The
labels increase counterclockwise around a positive vertex and clockwise around a negative one.
The labels carry signs of their own, and the two ends of an edge obey the parity rule: the product
of the vertex sign and the label sign is positive at one end and negative at the other.  In
particular the two ends of an edge differ.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the parity rule of the graphs of two surfaces is part of a labelled graph; without it two vertices of one sign may be joined by equally labelled endpoints, and then a great web need not contain a Scharlemann cycle; for `m = 0` the labels would be all integers, and the uses take `m` positive. -/
structure LabelledGraph (V : Type*) (m : ℕ) where
  /-- The other end of the edge at an endpoint. -/
  partner : Equiv.Perm (V × ZMod m)
  partner_partner : ∀ d, partner (partner d) = d
  /-- The sign of a vertex. -/
  vertexSign : V → ℤˣ
  /-- The sign of a label, that is, of a boundary circle of the other surface. -/
  labelSign : ZMod m → ℤˣ
  parity_rule : ∀ d,
    vertexSign (partner d).1 * labelSign (partner d).2 = -(vertexSign d.1 * labelSign d.2)

namespace LabelledGraph

variable {V F : Type*} {m : ℕ} (Γ : LabelledGraph V m) (face : V × ZMod m → F)

/-- The corner that follows an endpoint counterclockwise around its vertex. -/
def ccwCorner (d : V × ZMod m) : V × ZMod m :=
  (d.1, if Γ.vertexSign d.1 = 1 then d.2 else d.2 - 1)

/-- The corner that precedes an endpoint counterclockwise around its vertex. -/
def cwCorner (d : V × ZMod m) : V × ZMod m :=
  (d.1, if Γ.vertexSign d.1 = 1 then d.2 - 1 else d.2)

/-- The map `face` is a *face map* of the labelled graph drawn on an oriented surface: it gives
the face of each corner, and the two corners on one side of an edge lie in one face.  Seen from
the two ends, that side is the one following the first end and preceding the second.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the surface is recorded only by the map from corners to faces; faces may have any shape. -/
def IsFaceMap : Prop :=
  ∀ d, face (Γ.ccwCorner d) = face (Γ.cwCorner (Γ.partner d))

/-- The faces `a` and `b` are the two sides of an edge with an end in `B`. -/
def Crosses (B : Set (V × ZMod m)) (a b : F) : Prop :=
  ∃ d ∈ B, a = face (Γ.ccwCorner d) ∧ b = face (Γ.cwCorner d)

/-- Two faces lie in *the same region* of the surface cut along the edges with endpoints in `A`
when one is reached from the other by crossing edges whose endpoints are outside `A`, in either
direction.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: a set of edges is given by the set of its endpoints, and a face is reached only across edges, not through vertices. -/
def SameRegion (A : Set (V × ZMod m)) (a b : F) : Prop :=
  Relation.EqvGen (Γ.Crosses face Aᶜ) a b

/-- The endpoints `d k`, with `k` in `ZMod p`, start the edges of a *simple cycle*: they lie at
distinct vertices, the edge at `d k` ends at the vertex of `d (k + 1)`, and it is not the edge that
leaves that vertex next. -/
def IsSimpleCycle {p : ℕ} (d : ZMod p → V × ZMod m) : Prop :=
  Function.Injective (fun k => (d k).1) ∧ (∀ k, (Γ.partner (d k)).1 = (d (k + 1)).1) ∧
    ∀ k, Γ.partner (d k) ≠ d (k + 1)

/-- *Every simple cycle separates*: `face` gives the face of each corner, and for every simple
cycle the faces fall into two sides such that an edge has one face on each side exactly when it is
an edge of the cycle, as for a graph on the sphere.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: separation by a cycle is read on the faces alone, as a two-colouring of them that changes exactly across the edges of the cycle. -/
def CyclesSeparate : Prop :=
  Γ.IsFaceMap face ∧ ∀ (p : ℕ) [NeZero p] (d : ZMod p → V × ZMod m), Γ.IsSimpleCycle d →
    ∃ side : F → Bool, ∀ e, side (face (Γ.ccwCorner e)) ≠ side (face (Γ.cwCorner e)) ↔
      ∃ k, e = d k ∨ e = Γ.partner (d k)

/-- The vertices `v k`, with `k` in `ZMod p`, and the label `i` form a *Scharlemann cycle* in the
set `L` of the graph with the faces `face`: it is a finite cycle of distinct vertices of `L`, all
of one sign, an edge runs from the label `i + 1` at `v k` to the label `i` at `v (k + 1)`, and the
cycle bounds a face, whose corners are exactly the corners between the labels `i` and `i + 1` at
the `v k`.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the faces are those of a face map of the graph and are named by it, as a graph need not be connected; `L` names a set in which the vertices are looked for, `Set.univ` leaving it free; a cycle may have a single edge, a loop. -/
def IsScharlemannCycle (L : Set V) {p : ℕ} (v : ZMod p → V) (i : ZMod m) : Prop :=
  p ≠ 0 ∧ Γ.IsFaceMap face ∧ Function.Injective v ∧ (∀ k, v k ∈ L) ∧
    (∀ k, Γ.vertexSign (v k) = Γ.vertexSign (v 0)) ∧
    (∀ k, Γ.partner (v k, i + 1) = (v (k + 1), i)) ∧
    ∀ c, face c = face (v 0, i) ↔ ∃ k, c = (v k, i)

end LabelledGraph

end Knot
