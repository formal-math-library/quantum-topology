/-
The volume of a hyperbolic structure with totally geodesic boundary, and Borel fundamental sets.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas

/-!
# Volume of hyperbolic 3-manifolds with totally geodesic boundary

Two charts of a hyperbolic structure with totally geodesic boundary differ by isometries, and these
preserve the hyperbolic volume of `H³`. So the hyperbolic volume, read in the charts, is a measure
on the manifold. If the manifold is an orbit space of a region of `H³`, its volume can also be found
from a set of representatives of the orbits.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.Atlas.IsVolume S μ`: the Borel measure `μ` on `M` is the volume
  measure of the hyperbolic structure `S`.
* `ComparisonTheorems.GeodesicBoundary.IsBorelFundamentalSet G D F`: the Borel set `F` in the region `D`
  has exactly one point in the orbit of each point of `D` under the group `G` of isometries.
-/

open MeasureTheory

namespace ComparisonTheorems.GeodesicBoundary

/-- The Borel measure `μ` on `M` is the volume measure of the hyperbolic structure `S` with totally
geodesic boundary: each chart carries `μ` to the hyperbolic volume. That is, a Borel set `B` in the
domain of a chart `φ` has as its measure the hyperbolic volume of `φ(B)`. A second countable `M` has
exactly one such measure, and in the coordinates `(x + i y, t)` of a chart it is `dx dy dt / t³`
(`Atlas.existsUnique_isVolume`). The volume of `M` is the total measure.

See more: purcell-hyperbolic-knot-theory p.43 ; purcell-hyperbolic-knot-theory p.106 -/
def Atlas.IsVolume {M : Type*} [TopologicalSpace M] (S : Atlas M) (μ : @Measure M (borel M)) :
    Prop :=
  ∀ φ ∈ S.atlas, ∀ B ⊆ φ.source, MeasurableSet[borel M] B → μ B = volume (φ '' B)

/-- The set `F` is a Borel fundamental set in the region `D` of `H³` for the group `G` of
isometries: a Borel subset of `D` that contains exactly one point of the orbit of each point of `D`.
The group is meant to map `D` to itself, which is not asked here.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Elstrodt, What is a fundamental domain?, arXiv:2308.11997; Morris, Introduction to Arithmetic
Groups, arXiv:math/0106063, Lemma 4.1.1 -/
structure IsBorelFundamentalSet (G : Subgroup (H3 ≃ᵢ H3)) (D F : Set H3) : Prop where
  /-- The set is a Borel set. -/
  measurableSet : MeasurableSet F
  /-- The set lies in the region. -/
  subset : F ⊆ D
  /-- The set contains exactly one point of each orbit. -/
  existsUnique : ∀ x ∈ D, ∃! y, y ∈ F ∧ ∃ g ∈ G, g x = y

end ComparisonTheorems.GeodesicBoundary
