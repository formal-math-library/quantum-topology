/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting

/-!
# Maps of twistings

A twisting of equivariant `K`-theory is a bundle of algebras of compact operators, given by its
principal bundle of frames.  A map of twistings is a map of the principal bundles of frames over a
map of the spaces.  It identifies the algebra over each point with the algebra over the image of the
point.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMap`: maps of twistings.
-/

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- The map `F` of the frames is a **map of twistings** from `τ'` to `τ` over the map `f` of the
spaces: it is continuous, lies over `f`, and commutes with the actions of the unitary group and of
`G`.  It is the same to ask that `F` commute with `G` and be, in any two charts, the multiplication
by a continuous function with values in the projective unitary group, as a morphism of fibre bundles
with this structure group is: `KTheory.CompactOperatorBundle.isBundleMap_iff_forall_chart`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.103.
See more: Michor, Topics in Differential Geometry, 18.6
Convention: a morphism of fibre bundles with structure group the projective unitary group, here of the principal bundles of frames, which commutes with `G`. -/
structure IsBundleMap (τ' : CompactOperatorBundle G X' H P') (τ : CompactOperatorBundle G X H P)
    (f : X' → X) (F : P' → P) : Prop where
  /-- The map of the frames is continuous. -/
  continuous_map : Continuous F
  /-- It lies over `f`. -/
  proj_map : ∀ p, τ.proj (F p) = f (τ'.proj p)
  /-- It commutes with the unitary group. -/
  map_act : ∀ p u, F (τ'.act p u) = τ.act (F p) u
  /-- It commutes with `G`. -/
  map_smul : ∀ (g : G) p, F (g • p) = g • F p

end KTheory.CompactOperatorBundle
