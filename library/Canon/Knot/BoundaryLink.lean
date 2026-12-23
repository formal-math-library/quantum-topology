/-
Boundary links: links whose components bound pairwise disjoint Seifert surfaces.
-/
import Canon.Manifold3.FiniteType

/-!
# Boundary links

A link in a 3-manifold is a boundary link when its components bound surfaces that do not meet
one another: each component has a Seifert surface, and the Seifert surfaces of distinct
components are disjoint.  A knot is a boundary link exactly when it has a Seifert surface, the
trivial links are boundary links, and the Hopf link is not one.

## Main definition

* `Knot.Link.IsBoundary L`: the link `L` is a boundary link.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The link `L` with `n` components in the 3-manifold `M` is a **boundary link**: there are
`n` pairwise disjoint compact orientable surfaces, smoothly embedded in `M`, the `i`-th of which
has the `i`-th component of `L` as its boundary.  This is the relation `Knot.Link.IsBoundaryLink`,
in which the surfaces are subsets of `M` and the `i`-th one is a Seifert surface
(`Knot.IsSeifertSurface`) of the `i`-th component.

See more: ohtsuki-problems-invariants p.145
See more: ohtsuki-problems-invariants p.145
Convention: the surfaces are Seifert surfaces, hence connected: a surface whose boundary is one circle has one component with boundary, and its closed components may be left out; the ambient space is any manifold modelled on `ℝ³`, the source's case being an integral homology sphere. -/
def Link.IsBoundary (L : Link (𝓡 3) M n) : Prop :=
  L.IsBoundaryLink

end Knot
