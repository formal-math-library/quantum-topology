/-
Boundary arcs of a punctured surface.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Basic

/-!
# Boundary arcs

* `Manifold.IsBoundaryArc I P a`: the set `a` is a boundary arc, also called a boundary edge, of
  the manifold with boundary `S`, modelled through `I`, punctured along the set `P`: a connected
  component of the subspace `∂S \ P`.

`Sanity.lean` proves that boundary arcs are connected, avoid `P`, are maximal among the
connected subsets of `∂S \ P`, and partition `∂S \ P`; that they are the connected components
of the subspace `∂S \ P` in Mathlib's sense; and that the annulus with one puncture on each
boundary circle has exactly two boundary arcs, the two punctured circles.
-/

namespace Manifold

/-- The set `a` is a **boundary arc**, or boundary edge, of the punctured surface `(S, P)`:
a connected component of the subspace `∂S \ P` of `S`, that is, the connected component in
`∂S \ P` of one of its points. Here `∂S` is the boundary of `S` as a manifold with boundary
modelled through `I`.

Convention: a punctured surface is a compact oriented surface `S` with a finite set `P` that meets every connected component of `∂S`; the definition is stated for every manifold with boundary `S` and every set `P` of points of `S`.

See more: korinman-unicity-reduced-stated p.3
See more: le-triangular p.5 -/
def IsBoundaryArc {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] (P : Set S) (a : Set S) : Prop :=
  ∃ x ∈ I.boundary S \ P, a = connectedComponentIn (I.boundary S \ P) x

end Manifold
