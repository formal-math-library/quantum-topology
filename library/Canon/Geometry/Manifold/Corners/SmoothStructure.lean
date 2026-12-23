import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Manifolds with corners, by atlases

A manifold with corners of dimension `k` is a space with a class of atlases whose charts take
values in the quadrant `ℝ^k_+ = [0, ∞)^k` and whose transition maps are restrictions of
diffeomorphisms between open subsets of `ℝ^k`.

## Main definitions

* `SmoothAtlasWithCorners M k`: a smooth atlas with corners on `M`.
* `SmoothAtlasWithCorners.Equivalent`: two atlases are equivalent when their union is an atlas.
* `SmoothStructureWithCorners M k`: the classes of atlases, and
  `SmoothAtlasWithCorners.smoothStructure`, the class of an atlas.
* `SmoothManifoldWithCorners k`: a `k`-dimensional manifold with corners.

The quadrant is Mathlib's `EuclideanQuadrant k`, a subtype of `EuclideanSpace ℝ (Fin k)`, and a
chart is an `OpenPartialHomeomorph` from `M` to it.
-/

open scoped ContDiff

universe u

/-- A *smooth atlas with corners* of dimension `k` on a space `M`: a set of charts, each a
homeomorphism `φ` from an open subset `U = φ.source` of `M` onto an open subset of
`ℝ^k_+ = [0, ∞)^k`, such that the domains cover `M` and, for any two charts `φ`, `ψ` whose domains
`U`, `V` meet, the transition map `ψ ∘ φ⁻¹ : φ (U ∩ V) → ψ (U ∩ V)` is the restriction to `ℝ^k_+` of
a diffeomorphism `G` between open subsets of `ℝ^k`: the part of the domain of `G` lying in
`ℝ^k_+` is `φ (U ∩ V)`, and `G (φ x) = ψ x` for `x` in `U ∩ V`. A diffeomorphism between open
subsets of `ℝ^k` is an `OpenPartialHomeomorph` of `ℝ^k` that is `C^∞` on its source and whose
inverse is `C^∞` on its target.
Convention: `M` is any topological space; the atlas is a set of charts, so that a chart occurs in it once.
See more: lauda-pfeiffer-open-closed-strings p.12 -/
structure SmoothAtlasWithCorners (M : Type*) [TopologicalSpace M] (k : ℕ) where
  /-- The charts of the atlas. -/
  charts : Set (OpenPartialHomeomorph M (EuclideanQuadrant k))
  /-- The domains of the charts cover `M`. -/
  covers : ∀ x : M, ∃ φ ∈ charts, x ∈ φ.source
  /-- Each transition map is the restriction to `ℝ^k_+` of a diffeomorphism between open subsets
  of `ℝ^k`. -/
  transition : ∀ φ ∈ charts, ∀ ψ ∈ charts, (φ.source ∩ ψ.source).Nonempty →
    ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = φ '' (φ.source ∩ ψ.source) ∧
        ∀ x ∈ φ.source ∩ ψ.source, G (φ x).1 = (ψ x).1

/-- Two smooth atlases with corners on `M` are *equivalent* when their union is again a smooth
atlas with corners on `M`: some atlas has as charts those of the first together with those of
the second. -/
def SmoothAtlasWithCorners.Equivalent {M : Type*} [TopologicalSpace M] {k : ℕ}
    (A B : SmoothAtlasWithCorners M k) : Prop :=
  ∃ C : SmoothAtlasWithCorners M k, C.charts = A.charts ∪ B.charts

/-- A *smooth structure with corners* of dimension `k` on `M`: a class of smooth atlases with
corners on `M` under `SmoothAtlasWithCorners.Equivalent`, as an element of the quotient of the
atlases by that relation. -/
def SmoothStructureWithCorners (M : Type*) [TopologicalSpace M] (k : ℕ) : Type _ :=
  Quot (SmoothAtlasWithCorners.Equivalent (M := M) (k := k))

/-- The smooth structure with corners that an atlas defines: its class. -/
def SmoothAtlasWithCorners.smoothStructure {M : Type*} [TopologicalSpace M] {k : ℕ}
    (A : SmoothAtlasWithCorners M k) : SmoothStructureWithCorners M k :=
  Quot.mk _ A

/-- A `k`-dimensional *manifold with corners*: a space `M` with a chosen smooth structure with
corners, that is, a class of smooth atlases with corners on `M`
(`SmoothStructureWithCorners`). The charts of such an atlas are homeomorphisms from open subsets
of `M` onto open subsets of `ℝ^k_+ = [0, ∞)^k`, with transition maps the restrictions of
diffeomorphisms between open subsets of `ℝ^k`, and two atlases lie in one class when their union
is an atlas.
Convention: that `M` is a topological manifold with boundary is recorded as `M` being Hausdorff and second countable; that `M` is locally homeomorphic to open subsets of `ℝ^k_+` is given by the charts of any atlas in the class.
See more: lauda-pfeiffer-open-closed-strings p.12
See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: freed-teleman-gapped-boundary-3d p.31 -/
structure SmoothManifoldWithCorners (k : ℕ) where
  /-- The underlying space `M`. -/
  carrier : Type u
  /-- The topology of `M`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- `M` is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- `M` is second countable. -/
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The chosen smooth structure with corners on `M`. -/
  smoothStructure : SmoothStructureWithCorners carrier k

namespace SmoothManifoldWithCorners

instance instTopologicalSpaceCarrier {k : ℕ} (X : SmoothManifoldWithCorners k) :
    TopologicalSpace X.carrier :=
  X.topologicalSpace

instance instT2SpaceCarrier {k : ℕ} (X : SmoothManifoldWithCorners k) : T2Space X.carrier :=
  X.t2Space

instance instSecondCountableTopologyCarrier {k : ℕ} (X : SmoothManifoldWithCorners k) :
    SecondCountableTopology X.carrier :=
  X.secondCountableTopology

end SmoothManifoldWithCorners
