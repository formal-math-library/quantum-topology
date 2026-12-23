/-
Hyperbolic structures with totally geodesic boundary and their volume.
-/
import Canon.Hyperbolic.Manifold

/-!
# Hyperbolic structures with totally geodesic boundary

A hyperbolic 3-manifold with totally geodesic boundary lifts to a convex region of hyperbolic
3-space `H³` that is bounded by planes: the universal cover is such a region `D`, and the manifold
is the orbit space of `D` by a group of isometries of `H³` that maps `D` to itself.  The boundary
of the manifold is the image of the planes.

## Main definitions

* `Hyperbolic.GeodesicBoundaryStructure M`: such a region and group, with a homeomorphism from
  `M` onto the orbit space.
* `Hyperbolic.GeodesicBoundaryStructure.volume`: the hyperbolic volume of the orbit space.
* `Hyperbolic.geodesicBoundaryVolume M`: the volume of a space as a hyperbolic manifold with
  totally geodesic boundary.
-/

open scoped ENNReal

namespace Hyperbolic

/-- The vertical plane over the imaginary axis, a totally geodesic plane of `H³`; every totally
geodesic plane is its image under an isometry. -/
def verticalPlane : Set UpperHalfSpace :=
  {p | p.z.re = 0}

/-- A hyperbolic structure with totally geodesic boundary on a space `M`: a closed convex region
`D` of `H³` with non-empty interior, whose frontier is not empty and is made of totally geodesic
planes; a group `Γ` of isometries of `H³` that maps `D` to itself and acts freely and properly
discontinuously; and a homeomorphism from `M` onto the orbit space of `D` by `Γ`.  The boundary of
`M` corresponds to the frontier of `D`, and it is not empty.

A space `M` has such a structure exactly when it is a complete hyperbolic 3-manifold with non-empty
totally geodesic boundary in the sense of charts into half-spaces of `H³`:
`ComparisonTheorems.GeodesicBoundary.exists_isComplete_iff_nonempty_geodesicBoundaryStructure`.

See more: purcell-hyperbolic-knot-theory p.289
See more: bdky-growth-quantum-6j p.2
Convention: the structure is its universal cover in `H³`, convex in that it contains the geodesic segment of any two of its points; the boundary planes are then pairwise disjoint; `Γ` may reverse orientation, and neither compactness of `M` nor finite volume is asked. -/
structure GeodesicBoundaryStructure (M : Type*) [TopologicalSpace M] where
  /-- The universal cover of `M`, as a region of `H³`. -/
  domain : Set UpperHalfSpace
  /-- The group of covering transformations. -/
  Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- The region is closed. -/
  isClosed : IsClosed domain
  /-- The region has interior points. -/
  interior_nonempty : (interior domain).Nonempty
  /-- The region contains the geodesic segment of any two of its points. -/
  convex : ∀ p ∈ domain, ∀ q ∈ domain, ∀ x, dist p x + dist x q = dist p q → x ∈ domain
  /-- The boundary is not empty. -/
  frontier_nonempty : (frontier domain).Nonempty
  /-- Each frontier point lies on a totally geodesic plane contained in the frontier. -/
  exists_plane : ∀ p ∈ frontier domain, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    p ∈ g '' verticalPlane ∧ g '' verticalPlane ⊆ frontier domain
  /-- The group maps the region to itself. -/
  image_domain : ∀ g ∈ Γ, g '' domain = domain
  /-- Only the identity of `Γ` has a fixed point. -/
  free : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1
  /-- Each closed ball meets only finitely many of its translates. -/
  properlyDiscontinuous : ∀ (c : UpperHalfSpace) (r : ℝ),
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite
  /-- The identification of `M` with the orbit space of the region. -/
  homeomorph : M ≃ₜ Quot fun x y : domain => ∃ g ∈ Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace)

namespace GeodesicBoundaryStructure

variable {M : Type*} [TopologicalSpace M]

/-- The hyperbolic volume of a structure with totally geodesic boundary: the supremum of the
volumes of the measurable subsets of the region that are disjoint from each of their translates
by the elements of `Γ` other than the identity.  A fundamental domain attains it.

See more: purcell-hyperbolic-knot-theory p.289
Convention: the volume is given with no choice of a fundamental domain, as for complete structures without boundary. -/
protected noncomputable def volume (S : GeodesicBoundaryStructure M) : ℝ≥0∞ :=
  ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ B ⊆ S.domain ∧
      ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B},
    MeasureTheory.volume B

end GeodesicBoundaryStructure

/-- The hyperbolic volume of a space `M` as a manifold with totally geodesic boundary: the infimum
of the volumes of the hyperbolic structures with totally geodesic boundary on `M`.  When `M` is
compact there is at most one such structure up to isometry (Mostow rigidity), and the infimum is
its volume.

See more: bdky-growth-quantum-6j p.2
See more: purcell-hyperbolic-knot-theory p.289
Convention: the infimum over all the structures, so that none is chosen; it is `⊤` when `M` has no structure. -/
protected noncomputable def geodesicBoundaryVolume (M : Type*) [TopologicalSpace M] : ℝ≥0∞ :=
  ⨅ S : GeodesicBoundaryStructure M, S.volume

end Hyperbolic
