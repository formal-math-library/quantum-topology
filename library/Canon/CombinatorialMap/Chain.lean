import Canon.CombinatorialMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

/-!
# Chains modulo 2 on a combinatorial map

A function `E → ZMod 2` on the edges of a combinatorial map is a chain modulo 2: a set of edges,
each taken once. This file defines the chain attached to a vertex (its star) and to a list of
darts (the edges it runs along). In both an edge that occurs twice cancels. The boundary of a face
is the star of the face in the dual map.

## Main definitions

* `CombinatorialMapB.star`: the edges at a vertex, a loop counting twice.
* `CombinatorialMapB.pathChain`: the edges of a list of darts, counted with multiplicity.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Fintype D]

/-- The star of a vertex `v` of a combinatorial map, as a chain modulo 2: its value at an edge `e`
is the number of ends of `e` at `v`, reduced modulo 2. An edge with one end at `v` has value `1`,
a loop at `v` and an edge that does not meet `v` have value `0`. This is the coboundary of the
vertex. For a face `p`, the star of `p` in the dual map, `M.dual.star p`, is the boundary of the
face: its value at `e` is the number of sides of `e` on `p`, reduced modulo 2, so an edge with `p`
on both sides has value `0`.

See more: standard textbooks -/
def star [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) (v : V) : E → ZMod 2 :=
  fun e => ((Finset.univ.filter fun d => M.vert d = v ∧ M.edge d = e).card : ZMod 2)

/-- The chain modulo 2 of a list of darts of a combinatorial map: its value at an edge `e` is the
number of darts of the list that lie on `e`, reduced modulo 2. For an edge path it records the
edges that the path runs along an odd number of times; for a path in the dual map, the edges that
it crosses an odd number of times.

See more: standard textbooks -/
def pathChain [DecidableEq E] (M : CombinatorialMapB D V E F) (γ : List D) : E → ZMod 2 :=
  fun e => (((γ.map M.edge).count e : ℕ) : ZMod 2)

end CombinatorialMapB
