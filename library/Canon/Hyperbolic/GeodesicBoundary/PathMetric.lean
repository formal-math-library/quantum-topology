/-
The path metric, completeness and holonomy of hyperbolic structures with totally geodesic boundary.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Topology.Covering.Deck
import Canon.Topology.UniversalCover
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval

/-!
# The path metric of a hyperbolic manifold with totally geodesic boundary

A space `M` with an atlas of half-space charts has a distance: the infimum of the lengths of the
paths that join two points, where the charts measure the length of a path in hyperbolic 3-space
`H³`.  In the same way a covering space of `M`, such as the universal cover, has a distance.  The
structure is complete when `M` is a complete metric space.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.Atlas.pathEDist S p x y`: the distance of two points of a space
  over `M`; for the identity map `p` it is the distance of `M`.
* `ComparisonTheorems.GeodesicBoundary.Atlas.IsComplete S`: the structure is complete.
* `ComparisonTheorems.GeodesicBoundary.Atlas.IsHolonomy S p dev h`: the homomorphism `h` is the holonomy
  of the developing map `dev`.
* `ComparisonTheorems.GeodesicBoundary.orbitEDist Γ x y`: the distance of the orbits of two points of
  `H³`.
-/

open scoped ENNReal

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- The path distance of a space `E` over the space `M` with the hyperbolic structure `S`: the
infimum of the lengths of the paths `γ` in `E` from `x` to `y`.  The length of `γ` is measured after
the map `p : E → M`, in hyperbolic 3-space `H³`: continuing a chart of `S` along the path `p ∘ γ`
gives a path `δ` in `H³`, a development along `p ∘ γ`, and the length is the total variation of
`δ`.  It is the same for every such `δ`, because `δ` is near each time a chart after `p ∘ γ`, up to
an isometry of `H³`.

For the identity map `p` of `M` this is the path distance of `M` itself.  For a covering `p` it is
the path distance of the covering space, with the structure for which `p` is a local isometry.

See more: thurston-gt3m-notes p.46 ; purcell-hyperbolic-knot-theory p.72
Convention: the length of a path is the total variation of its development in `H³`, which for a piecewise smooth path is its length for the Riemannian metric; the distance is `∞` when no path of finite length joins the points. -/
def Atlas.pathEDist (S : Atlas M) (p : C(E, M)) (x y : E) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (δ : unitInterval → H3) (_ : S.IsDevelopment (p.comp γ.toContinuousMap) δ),
    eVariationOn δ Set.univ

/-- The hyperbolic structure `S` with totally geodesic boundary on `M` is complete: the path
distance of `M` is the distance of a complete metric space.

See more: thurston-gt3m-notes p.46
Convention: completeness is that of the path metric and not that of the developing map, which is no covering of `H³` when there is a boundary; points that no path joins are at distance `∞`. -/
def Atlas.IsComplete (S : Atlas M) : Prop :=
  ∃ _ : EMetricSpace M, (∀ x y : M, edist x y = S.pathEDist (.id M) x y) ∧ CompleteSpace M

/-- The homomorphism `h` from the group of covering transformations of the universal covering
`p : E → M` to the isometry group of `H³` is the holonomy of the hyperbolic structure `S` on `M` for
the developing map `dev`: `dev ∘ τ = h τ ∘ dev` for every covering transformation `τ`.

See more: thurston-gt3m-notes p.45
Convention: the model space is `H³`, the structure group its full isometry group, and the manifold may have a totally geodesic boundary; if it is not connected, the covering is that of one component. -/
structure Atlas.IsHolonomy (S : Atlas M) (p : C(E, M)) (dev : E → H3)
    (h : deckTransformations p →* (H3 ≃ᵢ H3)) : Prop where
  /-- The map `dev` is a developing map of the structure. -/
  isDevelopingMap : S.IsDevelopingMap p dev
  /-- A covering transformation changes the developing map by its holonomy. -/
  comp_eq : ∀ τ : deckTransformations p, dev ∘ (τ : E ≃ₜ E) = h τ ∘ dev

/-- The distance in an orbit space of `H³` or of a part of `H³`: for a group `Γ` of isometries of
`H³`, the infimum of the distances between points of the orbits of `x` and `y`.

See more: standard textbooks -/
def orbitEDist (Γ : Subgroup (H3 ≃ᵢ H3)) (x y : H3) : ℝ≥0∞ :=
  ⨅ g : Γ, edist (g.1 x) y

end ComparisonTheorems.GeodesicBoundary
