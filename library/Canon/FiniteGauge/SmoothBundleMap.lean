/-
Maps of principal bundles with discrete structure group over manifolds.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Bordism.Covering.Charts

/-!
# Maps of principal bundles over manifolds

A map of principal `Γ`-bundles, from a bundle `P'` over a manifold `M'` to a bundle `P` over a
manifold `M`, is a smooth map of the total spaces that commutes with the action of `Γ`.  It
carries the fibres of `P'` to fibres of `P`, so it induces a map of the bases; the morphisms of
bundles over one base (`FiniteGauge.PrincipalBundleB.Hom`) are the maps of bundles that induce
the identity.

The bundles of `FiniteGauge.PrincipalBundleB` are coverings of a space.  Over a manifold the
total space of a covering is a manifold by the charts of the base read through the local
inverses of the projection, and the projection is then a local diffeomorphism.  Smoothness of a
map of total spaces is meant for these charts.

## Main definitions

* `FiniteGauge.PrincipalBundleB.SmoothBundleMap I' I P' P`: the maps of `Γ`-bundles from `P'` to
  `P`, bundles over manifolds with the models `I'` and `I`.
* `FiniteGauge.PrincipalBundleB.chartedSpaceTotalSpace H P`: the charts of the total space of a
  bundle `P` over a space with charts in `H`.
-/

universe u u' v

namespace FiniteGauge

namespace PrincipalBundleB

open scoped Manifold ContDiff

variable {Γ : Type v} [Group Γ] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M' : Type u'}
  [TopologicalSpace M'] [ChartedSpace H' M'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The charts of the total space of a principal bundle with discrete group over a space `M`
with charts in `H`: the charts of `M` composed with the local inverses of the projection, which
is a local homeomorphism.  Over a manifold they make the total space a manifold and the
projection a local diffeomorphism. -/
@[reducible]
noncomputable def chartedSpaceTotalSpace (H : Type*) [TopologicalSpace H] [ChartedSpace H M]
    (P : PrincipalBundleB Γ M) : ChartedSpace H P.TotalSpace :=
  P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.pullbackChartedSpace

/-- A **map of `Γ`-bundles** from the principal `Γ`-bundle `P'` over the manifold `M'` to the
principal `Γ`-bundle `P` over the manifold `M`: a smooth map `φ` of the total spaces which
commutes with the right actions of the structure group, `φ (p · g) = φ p · g` for every point
`p` of `P'` and every `g` in `Γ`.  The total spaces are manifolds with the charts lifted from
the bases (`FiniteGauge.PrincipalBundleB.chartedSpaceTotalSpace`).  Nothing is asked of the
bases: `φ` carries orbits into orbits, hence induces a map `M' → M`, sending the image of `p`
to the image of `φ p`.

See more: freed-quinn-finite-gauge-group p.4
See more: freed-quinn-finite-gauge-group p.4
Convention: bundles are coverings, as in `FiniteGauge.PrincipalBundleB`, for any discrete group, their total spaces manifolds by the charts lifted from the bases; the right action of `g` is the action of `op g`. -/
@[ext]
structure SmoothBundleMap (P' : PrincipalBundleB Γ M') (P : PrincipalBundleB Γ M) where
  /-- The map of total spaces. -/
  toFun : P'.TotalSpace → P.TotalSpace
  /-- The map is smooth for the charts of the total spaces lifted from the bases. -/
  contMDiff_toFun :
    letI := P'.chartedSpaceTotalSpace H'
    letI := P.chartedSpaceTotalSpace H
    ContMDiff I' I ∞ toFun
  /-- The map commutes with the action of the structure group. -/
  map_smul' : ∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), toFun (g • p) = g • toFun p

end PrincipalBundleB

end FiniteGauge
