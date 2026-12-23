import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Relation

/-!
# Trivalent ribbon graphs

An open surface of negative Euler characteristic retracts onto a trivalent graph, and the surface
is recovered from the graph together with the cyclic order of the three edge ends at each vertex.
This file contains that combinatorial datum in the form used for the coordinates of Fock and
Goncharov: the edges are indexed by a type `E`, every edge `e` has the two ends `(e, false)` and
`(e, true)`, and one permutation of the edge ends records the counterclockwise rotation at the
vertices.

## Main definitions

* `FockGoncharov.TrivalentRibbonGraph E`: a trivalent ribbon graph with edges indexed by `E`.
* `FockGoncharov.otherEnd`: the permutation exchanging the two ends of every edge.
* `FockGoncharov.TrivalentRibbonGraph.left`, `right`: the edge end reached by running along an
  edge and turning left, respectively right, at its far vertex.
* `FockGoncharov.TrivalentRibbonGraph.Hole`: the holes of the surface, as face paths.
* `FockGoncharov.TrivalentRibbonGraph.IsConnected`: the graph is connected.
-/

namespace FockGoncharov

variable {E : Type*}

/-- The permutation of the edge ends that exchanges the two ends `(e, false)` and `(e, true)` of
every edge `e`. -/
def otherEnd : Equiv.Perm (E × Bool) :=
  Equiv.prodCongr (Equiv.refl E) Equiv.boolNot

/-- A trivalent ribbon graph with edges indexed by `E`: a graph all of whose vertices have valence
three, with a cyclic order of the three edge ends at each vertex. An edge end (a flag) is a pair
`(e, b)`: the edge `e` has the two ends `(e, false)` and `(e, true)`. The permutation `rot` sends
an edge end to the next one at the same vertex; it has order three and no fixed point, so its
cycles, the vertices, are triples of edge ends. Loops and multiple edges are allowed, the graph
may be empty or disconnected, and `E` may be infinite.

For a graph drawn on an oriented surface the order is the counterclockwise one of the source
(p.45): the rotation in the sense of the orientation of the surface. The source draws that
orientation clockwise on its pictures (p.28, p.82), so there `rot` runs clockwise.

See more: fock-goncharov-moduli-local-systems p.45
See more: fock-goncharov-moduli-local-systems p.46
See more: fock-goncharov-moduli-local-systems p.82
Convention: edge ends are the pairs (e, b), b a Boolean; rot is the cyclic order at a vertex, on an oriented surface the counterclockwise order of p.45; the source draws the orientation clockwise (p.28, p.82), so rot runs clockwise in its pictures; the vertices are the cycles of rot, not a separate type. -/
structure TrivalentRibbonGraph (E : Type*) where
  /-- The next edge end counterclockwise at the same vertex. -/
  rot : Equiv.Perm (E × Bool)
  /-- Every vertex has at most three edge ends. -/
  rot_rot_rot : ∀ d, rot (rot (rot d)) = d
  /-- No vertex has a single edge end. -/
  rot_ne : ∀ d, rot d ≠ d

namespace TrivalentRibbonGraph

variable (Γ : TrivalentRibbonGraph E)

/-- The left turn. An edge end `d` is read as the oriented edge that leaves the vertex of `d`
along the edge of `d`. The path runs along this edge, arrives at the other end, and leaves along
the edge whose end comes just before the arriving end in the counterclockwise order; `Γ.left d`
is the end along which it leaves. -/
def left : Equiv.Perm (E × Bool) :=
  Γ.rot⁻¹ * otherEnd

/-- The right turn: the path runs along the edge of the edge end `d`, arrives at the other end
and leaves along the edge whose end comes just after the arriving end in the counterclockwise
order; `Γ.right d` is the end along which it leaves. -/
def right : Equiv.Perm (E × Bool) :=
  Γ.rot * otherEnd

/-- The holes of the surface of a trivalent ribbon graph: its face paths. A face path is a closed
path on the graph that turns left at every vertex, so it is a cycle of the permutation `Γ.left`,
and it runs around one hole of the surface, keeping the hole on its left. A hole is recorded as
the class of the oriented edges (edge ends) of its face path.

See more: fock-goncharov-moduli-local-systems p.46
Convention: a hole is the set of oriented edges that have it on their left, that is, a cycle of the left turn. -/
def Hole : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid Γ.left)

/-- The hole on the left of the oriented edge `d`. -/
def hole (d : E × Bool) : Γ.Hole :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.left) d

instance [Fintype E] [DecidableEq E] : DecidableEq Γ.Hole :=
  @Quotient.decidableEq _ (Equiv.Perm.SameCycle.setoid Γ.left)
    fun a b => inferInstanceAs (Decidable (Γ.left.SameCycle a b))

instance [Fintype E] [DecidableEq E] : Fintype Γ.Hole :=
  @Quotient.fintype _ _ (Equiv.Perm.SameCycle.setoid Γ.left)
    fun a b => inferInstanceAs (Decidable (Γ.left.SameCycle a b))

/-- A trivalent ribbon graph is connected when it has an edge and any edge end can be reached
from any other by passing to the next end at the same vertex and to the other end of the same
edge.

See more: standard textbooks
Convention: the graph without edges is not connected, as for the connected graphs and spaces of Mathlib, which are not empty. -/
def IsConnected : Prop :=
  Nonempty E ∧
    ∀ d d' : E × Bool, Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d'

end TrivalentRibbonGraph

end FockGoncharov
