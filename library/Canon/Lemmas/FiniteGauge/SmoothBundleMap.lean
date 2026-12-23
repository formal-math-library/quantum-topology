/-
Maps of principal bundles over manifolds: smoothness and the map of the bases.
-/
import Canon.FiniteGauge.SmoothBundleMap
import Canon.Lemmas.FiniteGauge.BundleMap

/-!
# Maps of principal bundles over manifolds

The total space of a principal bundle with discrete group over a manifold is a manifold by the
charts lifted from the base (`FiniteGauge.PrincipalBundleB.chartedSpaceTotalSpace`), and its
projection is then a local diffeomorphism.  A continuous map of bundles is therefore smooth
exactly when the map it induces on the bases is smooth.  This file proves it and builds the
maps of bundles over manifolds (`FiniteGauge.PrincipalBundleB.SmoothBundleMap`) that are used
most: the identity, composites, morphisms over one base and the map out of a pull-back.

## Main definitions and results

* `FiniteGauge.PrincipalBundleB.isLocalDiffeomorph_proj`: the projection is a local
  diffeomorphism for the lifted charts.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.contMDiff_toFun_iff_base`: a continuous map of
  bundles is as smooth, for the lifted charts, as its map of bases.
* `FiniteGauge.PrincipalBundleB.SmoothBundleMap.toContinuousBundleMap`: the continuous map of
  bundles beneath a map of bundles over manifolds, and
  `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.toSmoothBundleMap`, the way back for a smooth
  map of bases.
* `FiniteGauge.PrincipalBundleB.SmoothBundleMap.id`, `.comp`, `.ofPullback` and
  `FiniteGauge.PrincipalBundleB.Hom.toSmoothBundleMap`.
-/

universe u u' u'' v

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory Topology

open scoped Manifold ContDiff

section Lifted

variable {Γ : Type v} [Group Γ] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type u'}
  [TopologicalSpace M'] [ChartedSpace H' M'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type u''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {P' : PrincipalBundleB Γ M'} {P : PrincipalBundleB Γ M} {P'' : PrincipalBundleB Γ M''}

/-- Over a manifold of class `C^n`, the total space of a bundle is a manifold of class `C^n` by
the charts lifted from the base. -/
theorem isManifold_totalSpace (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞) [IsManifold I n M]
    (P : PrincipalBundleB Γ M) :
    letI := P.chartedSpaceTotalSpace H
    IsManifold I n P.TotalSpace :=
  P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isManifold_pullbackChartedSpace I n

/-- Over a manifold of class `C^n`, the projection of a bundle is a local diffeomorphism of
class `C^n` for the charts of the total space lifted from the base. -/
theorem isLocalDiffeomorph_proj (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞) [IsManifold I n M]
    (P : PrincipalBundleB Γ M) :
    letI := P.chartedSpaceTotalSpace H
    IsLocalDiffeomorph I I n P.proj :=
  P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace
    I n

/-- A continuous map of bundles over manifolds is of class `C^n`, for the charts of the total
spaces lifted from the bases, exactly when the map it induces on the bases is. -/
theorem ContinuousBundleMap.contMDiff_toFun_iff_base {n : WithTop ℕ∞} [IsManifold I' n M']
    [IsManifold I n M] (φ : ContinuousBundleMap P' P) :
    letI := P'.chartedSpaceTotalSpace H'
    letI := P.chartedSpaceTotalSpace H
    ContMDiff I' I n φ.toFun ↔ ContMDiff I' I n φ.base := by
  let := P'.chartedSpaceTotalSpace H'
  let := P.chartedSpaceTotalSpace H
  exact ContinuousBundleMap.contMDiff_toFun_iff I' I n (P'.isLocalDiffeomorph_proj I' n)
    (P.isLocalDiffeomorph_proj I n) φ

namespace SmoothBundleMap

/-- A map of bundles over manifolds is continuous. -/
theorem continuous_toFun (φ : SmoothBundleMap I' I P' P) : Continuous φ.toFun := by
  let := P'.chartedSpaceTotalSpace H'
  let := P.chartedSpaceTotalSpace H
  exact φ.contMDiff_toFun.continuous

/-- The continuous map of bundles beneath a map of bundles over manifolds. -/
def toContinuousBundleMap (φ : SmoothBundleMap I' I P' P) : ContinuousBundleMap P' P where
  toFun := φ.toFun
  continuous_toFun := φ.continuous_toFun
  map_smul' := φ.map_smul'

/-- The map of bases induced by a map of bundles over manifolds is smooth. -/
theorem contMDiff_base [IsManifold I' ∞ M'] [IsManifold I ∞ M] (φ : SmoothBundleMap I' I P' P) :
    ContMDiff I' I ∞ φ.toContinuousBundleMap.base :=
  (ContinuousBundleMap.contMDiff_toFun_iff_base φ.toContinuousBundleMap).mp φ.contMDiff_toFun

/-- The identity map of a bundle over a manifold. -/
def id (I : ModelWithCorners ℝ E H) (P : PrincipalBundleB Γ M) : SmoothBundleMap I I P P where
  toFun := _root_.id
  contMDiff_toFun := by
    let := P.chartedSpaceTotalSpace H
    exact contMDiff_id
  map_smul' _ _ := rfl

/-- The composite of two maps of bundles over manifolds, the first applied first. -/
def comp (φ : SmoothBundleMap I'' I' P'' P') (ψ : SmoothBundleMap I' I P' P) :
    SmoothBundleMap I'' I P'' P where
  toFun := ψ.toFun ∘ φ.toFun
  contMDiff_toFun := by
    let := P''.chartedSpaceTotalSpace H''
    let := P'.chartedSpaceTotalSpace H'
    let := P.chartedSpaceTotalSpace H
    exact ψ.contMDiff_toFun.comp φ.contMDiff_toFun
  map_smul' g p := by simp only [Function.comp_apply, φ.map_smul', ψ.map_smul']

end SmoothBundleMap

/-- A continuous map of bundles over manifolds whose map of bases is smooth is a map of bundles
over manifolds. -/
def ContinuousBundleMap.toSmoothBundleMap [IsManifold I' ∞ M'] [IsManifold I ∞ M]
    (φ : ContinuousBundleMap P' P) (h : ContMDiff I' I ∞ φ.base) : SmoothBundleMap I' I P' P where
  toFun := φ.toFun
  contMDiff_toFun := (ContinuousBundleMap.contMDiff_toFun_iff_base φ).mpr h
  map_smul' := φ.map_smul'

/-- A morphism of bundles over one manifold, as a map of bundles over manifolds: it induces the
identity of the base, so it is smooth. -/
def Hom.toSmoothBundleMap (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    {P Q : PrincipalBundleB Γ M} (f : P ⟶ Q) : SmoothBundleMap I I P Q :=
  (Hom.toContinuousBundleMap f).toSmoothBundleMap (by
    rw [Hom.base_toContinuousBundleMap f]
    exact contMDiff_id)

/-- The map of bundles from the pull-back `f^*P` to `P`, for a smooth map `f` of manifolds. -/
def SmoothBundleMap.ofPullback {M' M : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I' ∞ M'] [IsManifold I ∞ M]
    (P : PrincipalBundleB Γ M) (f : C(M', M)) (hf : ContMDiff I' I ∞ f) :
    SmoothBundleMap I' I (P.pullback f) P :=
  (ContinuousBundleMap.ofPullback P f).toSmoothBundleMap (by
    rw [ContinuousBundleMap.base_ofPullback P f]
    exact hf)

end Lifted

end PrincipalBundleB

end FiniteGauge
