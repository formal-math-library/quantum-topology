/-
Edge-path homotopy in a graph with two-cells attached along closed walks.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Simple connectivity of a graph with two-cells

A graph together with a set of closed walks determines a two-dimensional complex: a cell is
attached along each of the walks.  Its fundamental group at a vertex is the group of closed walks
at that vertex up to edge-path homotopy: a step immediately retraced may be inserted or removed,
and so may the boundary of a cell.

## Main definitions

* `SimpleGraph.WalkHomotopic F p q`: the walks `p` and `q` are homotopic with fixed ends in the
  complex with cells along `F`.
* `SimpleGraph.IsSimplyConnectedWith F`: that complex is connected and simply connected.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Homotopy with fixed ends of walks in the two-complex obtained from the graph `G` by attaching
a cell along each closed walk in `F`: the equivalence relation in which a step that is
immediately retraced, or the boundary of a cell, may be removed from anywhere in a walk. -/
inductive WalkHomotopic (F : ∀ u, Set (G.Walk u u)) :
    ∀ {u v : V}, G.Walk u v → G.Walk u v → Prop
  /-- Every walk is homotopic to itself. -/
  | refl {u v : V} (p : G.Walk u v) : WalkHomotopic F p p
  /-- Homotopy is symmetric. -/
  | symm {u v : V} {p q : G.Walk u v} : WalkHomotopic F p q → WalkHomotopic F q p
  /-- Homotopy is transitive. -/
  | trans {u v : V} {p q r : G.Walk u v} :
      WalkHomotopic F p q → WalkHomotopic F q r → WalkHomotopic F p r
  /-- A step from `a` to `b` followed by the step back to `a` may be removed. -/
  | backtrack {u a b v : V} (p : G.Walk u a) (h : G.Adj a b) (q : G.Walk a v) :
      WalkHomotopic F (p.append (.cons h (.cons h.symm q))) (p.append q)
  /-- The boundary of a cell may be removed. -/
  | cell {u a v : V} (p : G.Walk u a) {c : G.Walk a a} (hc : c ∈ F a) (q : G.Walk a v) :
      WalkHomotopic F (p.append (c.append q)) (p.append q)

/-- The two-complex obtained from the graph `G` by attaching a cell along each closed walk in
`F` is *connected and simply connected*: any two vertices are joined by a walk, and every
closed walk is homotopic in the complex to the constant walk, so that the edge-path group at
every vertex is trivial.

See more: standard textbooks
Convention: the fundamental group of a two-complex is taken as its edge-path group, to which it is isomorphic; simply connected includes connected and nonempty. -/
def IsSimplyConnectedWith (F : ∀ u, Set (G.Walk u u)) : Prop :=
  G.Connected ∧ ∀ (u : V) (p : G.Walk u u), WalkHomotopic F p .nil

end SimpleGraph
