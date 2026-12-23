import Canon.Geometry.Manifold.QuotientNormalBundle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Tubular neighbourhoods of a submanifold

A tubular neighbourhood of a submanifold `V` of a smooth manifold `M`, with inclusion
`i : V → M`, is a smooth embedding in `M` of the total space of the normal bundle
`ν(i) = i*(TM)/TV` which is `i` on the zero section and sends the part of `ν(i)` over the
boundary of `V` into the boundary of `M`.

## Main definitions

* `Manifold.IsTubularNeighborhood I J i f`: the map `f` from the total space of the normal
  bundle of `i` to `M` is a tubular neighbourhood of `V` in `M`.

## Implementation notes

The total space of `ν(i)` is the quotient of the total space of the pullback `i*(TM)`, a smooth
manifold, by the quotient map `q`, and it is not given charts. For the smooth structure of the
quotient bundle `q` is a surjective submersion, so a map `f` out of `ν(i)` is smooth exactly when
`f ∘ q` is; and since `ν(i)` and `M` have the same dimension, `f` is an immersion exactly when
the differential of `f ∘ q` is onto at every point.
-/

namespace Manifold

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J ∞ M]

/-- The map `f` from the total space of the normal bundle `ν(i) = i*(TM)/TV` of a submanifold
`V` of a smooth manifold `M`, with inclusion `i : V → M`, to `M` is a *tubular neighbourhood* of
`V` in `M`: a smooth embedding whose restriction to the zero section is `i`, that is
`f(0_x) = i x` for every point `x` of `V`, and which sends the fibres of `ν(i)` over the boundary
of `V` into the boundary of `M`.

Convention: `i` may be any smooth map. `ν(i)` has the smooth structure of the quotient of `i*(TM)` by the map `q`: `f` is a smooth embedding when it is a topological embedding, `f ∘ q` is smooth and the differential of `f ∘ q` is onto everywhere (an immersion, as `ν(i)` and `M` have equal dimension). The source takes for `i` the inclusion of a compact submanifold with boundary in the boundary of `M` and transverse to it.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.208.
See more: Freed, Bordism: Old and New, Definition 3.6 (neat: Definition 3.1)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.209.
See more: Freed, Bordism: Old and New, Definition 3.6 (neat: Definition 3.1) -/
structure IsTubularNeighborhood (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M) : Prop where
  /-- `f` is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- `f` is smooth: its composite with the quotient map from `i*(TM)` is. -/
  contMDiff : ContMDiff (I.prod 𝓘(ℝ, F)) J ∞
    (f ∘ quotientNormalBundle.ofPullback J i (quotientNormalBundle I J i).1)
  /-- `f` is an immersion: the differential of its composite with the quotient map is onto. -/
  surjective_mfderiv : ∀ p, Function.Surjective
    (mfderiv (I.prod 𝓘(ℝ, F)) J
      (f ∘ quotientNormalBundle.ofPullback J i (quotientNormalBundle I J i).1) p)
  /-- On the zero section `f` is `i`. -/
  map_zero : ∀ x, f (quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x 0) = i x
  /-- The fibres over the boundary of `V` go into the boundary of `M`. -/
  map_boundary : ∀ p, (quotientNormalBundle I J i).2 p ∈ I.boundary V → f p ∈ J.boundary M

end Manifold
