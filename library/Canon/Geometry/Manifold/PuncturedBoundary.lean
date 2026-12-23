/-
The punctured boundary of a marked surface.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The punctured boundary of a marked surface

A marked surface `Ŝ = (S, {x₁, …, x_k})` is a compact oriented surface `S` with a finite set of
pairwise distinct marked points on its boundary.  Its punctured boundary is
`∂Ŝ = ∂S − {x₁, …, x_k}`, the boundary of `S` with the marked points removed.

## Main definitions

* `ModelWithCorners.puncturedBoundary 𝓜 S marked`: the punctured boundary of `S`, a manifold
  modelled on `𝓜`, with the finite set `marked` of marked points.
-/

open Set

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The *punctured boundary* `∂Ŝ = ∂S − {x₁, …, x_k}` of a marked surface
`Ŝ = (S, {x₁, …, x_k})`: the boundary of `S` with the marked points removed, as a set of points
of `S`.  Here `S` is a manifold with boundary modelled on `𝓜` and `marked` is the finite set
`{x₁, …, x_k}` of marked points; with no marked point, `∂Ŝ = ∂S`.  The source's `S` is a compact
oriented surface and its marked points lie on `∂S`; neither is needed to form `∂Ŝ`, and a marked
point off the boundary removes nothing.

See more: fock-goncharov-moduli-local-systems p.7; fock-goncharov-moduli-local-systems p.7 -/
def ModelWithCorners.puncturedBoundary (𝓜 : ModelWithCorners ℝ E H) (S : Type*)
    [TopologicalSpace S] [ChartedSpace H S] (marked : Finset S) : Set S :=
  𝓜.boundary S \ marked
