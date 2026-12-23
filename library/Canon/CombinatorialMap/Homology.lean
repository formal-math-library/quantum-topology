import Canon.CombinatorialMap.Chain
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The boundary of chains modulo 2 on a combinatorial map

A chain of edges modulo 2 has as boundary the chain of vertices that meet it an odd number of
times. The boundaries of faces span the space of bounding cycles; the cycles are the kernel of
the boundary map, and the first homology modulo 2 is the quotient of the two.

In the dual map vertices and faces are exchanged and the edges are kept, so that the coboundary of
a chain of edges is its boundary in the dual map and the space of coboundaries of sets of
vertices is the space of boundaries of the dual map.

## Main definitions

* `CombinatorialMapB.boundary`: the boundary map from chains of edges to chains of vertices.
* `CombinatorialMapB.boundaries`: the span of the boundaries of the faces.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Fintype D]

/-- The boundary map modulo 2 of a combinatorial map: a chain `z` of edges goes to the chain of
vertices whose value at `v` is the number, modulo 2, of ends at `v` of edges of `z`. A loop
contributes nothing. Applied to the dual map it is the coboundary map from chains of edges to
chains of faces.

See more: dklp-topological-quantum-memory p.7 -/
noncomputable def boundary [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2 :=
  Matrix.mulVecLin (Matrix.of M.star)

/-- The space of the chains of edges modulo 2 that bound: the sums of boundaries of faces, the
image of the chains of faces. For the dual map it is the space of coboundaries of chains of
vertices.

See more: dklp-topological-quantum-memory p.8 -/
noncomputable def boundaries [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) : Submodule (ZMod 2) (E → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range M.dual.star)

end CombinatorialMapB
