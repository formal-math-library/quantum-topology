/-
Regular triangulations of point configurations.
-/
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Regular triangulations

Heights `h` on the points of a configuration `A` lift `p` to `(p, h p)`.  A lower facet of the
convex hull of the lifted points lies on the graph of an affine function that is at most `h` on
`A`; the projections of these facets subdivide the convex hull of `A`, and the triangulations
that arise in this way are the regular ones.

## Main definitions

* `Geometry.IsLowerFacet A h F`: `F` is the set of the points of a lower facet.
* `Geometry.IsRegularTriangulation A R`: `R` is a regular triangulation of `A`.
-/

noncomputable section

namespace Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points `F` of `A` are those of a lower facet of the configuration lifted by the heights
`h`: some affine function is at most `h` on `A`, equal to it exactly on `F`, and `F` has the affine
span of `A`. -/
def IsLowerFacet (A : Set E) (h : E → ℝ) (F : Set E) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, (∀ p ∈ A, f p ≤ h p) ∧ F = {p ∈ A | f p = h p} ∧ affineSpan ℝ F = affineSpan ℝ A

/-- `R` is a **regular triangulation** of the configuration `A`, a finite set of points, which
need not span the space: for some heights of the points every lower facet of the lifted
configuration is a simplex, and `R` consists of the vertex sets of these facets, the simplices of
the dimension of `A`.

See more: ghrs-1-efficient-triangulations p.34
Convention: a configuration is a finite set, each point its own label, so the source's labelled points are taken to be distinct; a triangulation is given by the vertex sets of its simplices of the dimension of the configuration, their faces being understood; an infinite set has no regular triangulation. -/
def IsRegularTriangulation (A : Set E) (R : Set (Set E)) : Prop :=
  A.Finite ∧ ∃ h : E → ℝ, (∀ F, IsLowerFacet A h F → AffineIndependent ℝ ((↑) : F → E)) ∧
    R = {F | IsLowerFacet A h F}

end Geometry

end
