/-
Piecewise linear links in a triangulated space.
-/
import Canon.Triangulation.Basic

/-!
# Piecewise linear links

The links of a closed 3-manifold with a piecewise linear structure are its compact one-dimensional
piecewise linear submanifolds.  Each of them lies in the 1-skeleton of a triangulation, and in this
form they are defined here.

## Main definitions

* `ComparisonTheorems.TameLink.IsPLLink L`: the subset `L` of a space is a piecewise linear link.
-/

namespace ComparisonTheorems.TameLink

/-- A subset `L` of the space `W` is a **piecewise linear link** if edges of some triangulation `T`
of `W` form it: `L` is the union of a set `P` of edges of `T`, and each end of an edge in `P`
belongs to this edge, to one more edge in `P` and to no others.  So the edges in `P` line up to
closed curves without double points.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.3
See more: izmestiev-joswig-branched-coverings-triangulations p.23
Convention: `W` is any space, in the sources a closed 3-manifold; its piecewise linear structure, unique up to piecewise linear homeomorphism, is not fixed, so a link for any triangulation of `W` is one; a link is a subset without orientation and may be empty. -/
def IsPLLink {W : Type*} [TopologicalSpace W] (L : Set W) : Prop :=
  ∃ (T : TriangulationB W) (P : Finset (Finset (Fin T.numVertices))),
    (∀ e ∈ P, e ∈ T.faces ∧ e.card = 2) ∧ (∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) ∧
      ⋃ e ∈ P, T.simplex e = L

end ComparisonTheorems.TameLink
