/-
Hyperbolic structures with totally geodesic boundary, given by charts into half-spaces.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Hyperbolic.Manifold.HyperbolicSpace
import Canon.Topology.UniversalCover

/-!
# Hyperbolic 3-manifolds with totally geodesic boundary, given by charts

A hyperbolic 3-manifold with totally geodesic boundary is glued together from pieces of closed
half-spaces of hyperbolic 3-space `H³` by isometries of `H³`: it has an atlas of charts, each onto
a relatively open subset of a closed half-space, and two charts differ by isometries.  A point
that a chart sends into the plane that bounds the half-space is a boundary point.

The library also has complete manifolds of this kind in another form, as orbit spaces of convex
regions `D` of `H³`: `Hyperbolic.GeodesicBoundaryStructure`.  Here the region and the projection
from it to the manifold get names, for comparing the two forms.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.IsPlane P`, `ComparisonTheorems.GeodesicBoundary.IsClosedHalfSpace P`:
  the subset `P` of `H³` is a totally geodesic plane, a closed half-space.
* `ComparisonTheorems.GeodesicBoundary.Atlas M`: an atlas of half-space charts on the space `M`.
* `ComparisonTheorems.GeodesicBoundary.Atlas.boundary S`: the boundary points of `M`.
* `ComparisonTheorems.GeodesicBoundary.HyperbolicManifold M`: the structure of a hyperbolic 3-manifold
  with non-empty totally geodesic boundary on `M`.
* `ComparisonTheorems.GeodesicBoundary.Atlas.IsDevelopment S p dev`: the map `dev : E → H³` is near each
  point a chart after the map `p : E → M`, up to an isometry of `H³`.
* `ComparisonTheorems.GeodesicBoundary.Atlas.IsDevelopingMap S p dev`: the map `dev` on the universal
  covering space is a developing map of the structure.
* `ComparisonTheorems.GeodesicBoundary.region T`, `ComparisonTheorems.GeodesicBoundary.regionProj T`: the
  region of `H³` of a structure `T` that presents `M` as an orbit space, and the projection from
  this region onto `M`.
-/

open Filter Hyperbolic Topology

namespace ComparisonTheorems.GeodesicBoundary

/-- The subset `P` of hyperbolic 3-space `H³` is a totally geodesic plane.  In the upper half-space
model the planes are the vertical half-planes and the hemispheres with centre in `ℂ`.  They are the
images of one of them, the half-plane over the imaginary axis, under the isometries of `H³`.

See more: purcell-hyperbolic-knot-theory p.49 ; thurston-gt3m-notes p.19 -/
def IsPlane (P : Set H3) : Prop :=
  ∃ g : H3 ≃ᵢ H3, P = g '' {p | p.z.re = 0}

/-- The subset `P` of hyperbolic 3-space `H³` is a closed half-space: one of the two sides of a
totally geodesic plane, together with the plane.  In the upper half-space model one such set is
the side `Re z ≥ 0` of the vertical half-plane over the imaginary axis, and every other is its
image under an isometry of `H³`.  The plane that bounds `P` is the frontier of `P`.

See more: standard textbooks -/
def IsClosedHalfSpace (P : Set H3) : Prop :=
  ∃ g : H3 ≃ᵢ H3, P = g '' {p | 0 ≤ p.z.re}

/-- A hyperbolic structure with totally geodesic boundary on the space `M`, given by an atlas of
charts.  The charts are homeomorphisms from open subsets of `M`, which cover `M`, onto relatively
open subsets of closed half-spaces of hyperbolic 3-space `H³`: the image of a chart is the
intersection of an open subset of `H³` with a closed half-space.  Near each point in the domains
of two charts, the second chart is the first followed by an isometry of `H³`.

A chart onto an open subset of `H³` inside a half-space is allowed, so the boundary may be empty.
Nothing is asked of the space `M` here; `HyperbolicManifold` adds what the source asks.

See more: thurston-gt3m-notes p.42 ; thurston-gt3m-notes p.37
Convention: the atlas need not be maximal; a transition map agrees near each point with an isometry, which may reverse orientation; the boundary may be empty, the structure need not be complete, and the space is any topological space. -/
structure Atlas (M : Type*) [TopologicalSpace M] where
  /-- The charts, as bijections from subsets of `M` onto subsets of `H³`. -/
  atlas : Set (PartialEquiv M H3)
  /-- The domain of a chart is open. -/
  isOpen_source : ∀ φ ∈ atlas, IsOpen φ.source
  /-- A chart is continuous on its domain. -/
  continuousOn : ∀ φ ∈ atlas, ContinuousOn φ φ.source
  /-- The inverse of a chart is continuous on the image of the chart. -/
  continuousOn_symm : ∀ φ ∈ atlas, ContinuousOn φ.symm φ.target
  /-- The image of a chart is a relatively open subset of a closed half-space. -/
  exists_halfSpace : ∀ φ ∈ atlas, ∃ P, IsClosedHalfSpace P ∧ ∃ U, IsOpen U ∧ φ.target = U ∩ P
  /-- The domains of the charts cover the space. -/
  exists_mem_source : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source
  /-- Near a point in the domains of two charts, the second is the first followed by an isometry. -/
  transition : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : H3 ≃ᵢ H3, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)

/-- The boundary of a space `M` with a hyperbolic structure with totally geodesic boundary: the
set of the points that some chart, onto a relatively open subset of a closed half-space `P`, sends
into the plane that bounds `P`, the frontier of `P`.

See more: fnop-foundations-four-manifolds p.9 ; thurston-gt3m-notes p.42 -/
def Atlas.boundary {M : Type*} [TopologicalSpace M] (S : Atlas M) : Set M :=
  {x | ∃ φ ∈ S.atlas, x ∈ φ.source ∧ ∃ P, IsClosedHalfSpace P ∧
    (∃ U, IsOpen U ∧ φ.target = U ∩ P) ∧ φ x ∈ frontier P}

/-- The structure of a hyperbolic 3-manifold with non-empty totally geodesic boundary on the space
`M`: the space is connected, Hausdorff and second-countable, and it has an atlas of charts onto
relatively open subsets of closed half-spaces of `H³` that differ by isometries, for which the
boundary is not empty.  The manifold need not be complete, compact or orientable.

See more: thurston-gt3m-notes p.42 ; thurston-gt3m-notes p.37
Convention: a manifold is connected, Hausdorff and second-countable; the boundary is not empty. -/
structure HyperbolicManifold (M : Type*) [TopologicalSpace M] extends Atlas M where
  /-- The space is connected. -/
  connectedSpace : ConnectedSpace M
  /-- The space is Hausdorff. -/
  t2Space : T2Space M
  /-- The topology of the space has a countable basis. -/
  secondCountableTopology : SecondCountableTopology M
  /-- The boundary is not empty. -/
  boundary_nonempty : toAtlas.boundary.Nonempty

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- The map `dev : E → H³` is a development along the continuous map `p : E → M` to a space with the
hyperbolic structure `S`: near each point `e` of `E`, and for each chart `φ` whose domain contains
`p e`, it is the map `p` followed by `φ` and by an isometry of `H³`. -/
def Atlas.IsDevelopment (S : Atlas M) (p : C(E, M)) (dev : E → H3) : Prop :=
  ∀ e, ∀ φ ∈ S.atlas, p e ∈ φ.source → ∃ g : H3 ≃ᵢ H3, ∀ᶠ e' in 𝓝 e, dev e' = g (φ (p e'))

/-- The map `dev : E → H³` is a developing map of the hyperbolic structure `S` on `M`: the map
`p : E → M` is a universal covering, and near each point of `E` the map `dev` is the covering `p`
followed by a chart of `M` and by an isometry of `H³`.  It is unique up to an isometry of `H³`;
the continuation of a chart along the paths of `M` is such a map.

See more: thurston-gt3m-notes p.45
Convention: the model space is `H³` with its full isometry group; a totally geodesic boundary is allowed; the map is described by its local form, not by continuation of a chart along paths; if `M` is not connected, the covering is that of one component. In full: the model space is `H³`, the structure group its full isometry group, and the manifold may have a totally geodesic boundary; the developing map is described by what it is near each point, which for a continuation of a chart along the paths of `M` is the same. -/
structure Atlas.IsDevelopingMap (S : Atlas M) (p : C(E, M)) (dev : E → H3) : Prop where
  /-- The map `p` is a universal covering. -/
  isUniversalCovering : ∃ e₀ : E, IsUniversalCovering p e₀ (p e₀)
  /-- Near each point the map `dev` is a chart of `M` after `p`, up to an isometry of `H³`. -/
  isDevelopment : S.IsDevelopment p dev

/-- The region `D` of `H³` of a structure that presents `M` as the orbit space of `D` by a group of
isometries.

See more: purcell-hyperbolic-knot-theory p.289 -/
def region (T : GeodesicBoundaryStructure M) : Set H3 :=
  T.domain

/-- The projection onto `M` from the region `D` of a structure that presents `M` as the orbit space
of `D` by a group `Γ` of isometries: a point of `D` is sent to the point of `M` that corresponds to
its orbit under `Γ`.

See more: purcell-hyperbolic-knot-theory p.289 -/
noncomputable def regionProj (T : GeodesicBoundaryStructure M) : C(region T, M) :=
  ⟨fun q => T.homeomorph.symm (Quot.mk _ q),
    T.homeomorph.symm.continuous.comp continuous_quot_mk⟩

end ComparisonTheorems.GeodesicBoundary
