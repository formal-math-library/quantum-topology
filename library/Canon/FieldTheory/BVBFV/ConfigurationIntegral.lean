/-
Integrals over configurations of points in a manifold and on a boundary manifold.
-/
import Canon.Manifold.ChartFrame
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals over configurations with points on the boundary

Let `M` be an oriented manifold with boundary of dimension `n + 1` and `N` an oriented manifold of
dimension `n`, in the applications the boundary of `M`.  The configurations of `k` distinct points
of `M` and `m` distinct points of `N` form the interior, up to a null set, of the compactified
configuration space `C_{k,m}` of Fulton, MacPherson and Axelrod, Singer, so an integral over
`C_{k,m}` of a form which is smooth there is an absolutely convergent integral over them.

A form of top degree is given by its values at configurations on lists of tangent vectors of
`M^k × N^m`, which are those of an alternating map; its values at other tuples of points have no
meaning.  The space is oriented as the product `M × ⋯ × M × N × ⋯ × N`.

## Main definitions

* `Supplements.IsConfigurationForm`: some values are those of a form of top degree.
* `BVBFV.configurationFrame`: the coordinate frame of `M^k × N^m` in product charts.
* `BVBFV.IsConfigurationIntegrable`: absolute integrability over configurations.
* `BVBFV.configurationIntegral`: the integral over configurations.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The tangent vectors of `M^k × N^m` in the model spaces. -/
abbrev ConfigurationVector (n k m : ℕ) : Type :=
  (Fin k → EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → EuclideanSpace ℝ (Fin n))

end BVBFV

namespace Supplements

open BVBFV

/-- The values `F` on lists of tangent vectors are those of a form of top degree: at each
configuration of distinct points of the interior of `M` and distinct points of `N` they are the
values of an alternating map. -/
def IsConfigurationForm {n k m : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Type*}
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) : Prop :=
  ∀ x y, Function.Injective x → Function.Injective y →
    (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∃ Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ, ∀ w, F x y w = Ω w

end Supplements

namespace BVBFV

open Supplements

/-- The coordinates of `M^k × N^m`, numbered factor by factor: first those of the points of `M`,
then those of the points of `N`. -/
def coordinateIndex (n k m : ℕ) :
    Fin (k * (n + 1) + m * n) ≃ (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinate frame at the configuration `(x, y)` of the product of the charts at `(c, e)`. -/
def configurationFrame (c x : Fin k → M) (e y : Fin m → N)
    (i : Fin (k * (n + 1) + m * n)) : ConfigurationVector n k m :=
  match coordinateIndex n k m i with
  | Sum.inl (v, a) =>
      (Pi.single v (tangentCoordChange (𝓡∂ (n + 1)) (c v) (x v) (x v)
        (EuclideanSpace.single a 1)), 0)
  | Sum.inr (v, a) =>
      (0, Pi.single v (tangentCoordChange (𝓡 n) (e v) (y v) (y v) (EuclideanSpace.single a 1)))

/-- The product over the points of the signs of the coordinate frames for the orientations. -/
def configurationSign (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (c x : Fin k → M) (e y : Fin m → N) : ℝ :=
  (∏ v, Manifold.frameSign (oM.toFun (x v)) fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) (c v) (x v) (x v)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) *
    ∏ v, Manifold.frameSign (oN.toFun (y v)) fun a =>
      tangentCoordChange (𝓡 n) (e v) (y v) (y v)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- The coordinates in the product of the charts at `(c, e)` of the configurations of distinct
points. -/
def configurationTarget (c : Fin k → M) (e : Fin m → N) :
    Set ((Fin k → EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → EuclideanSpace ℝ (Fin n))) :=
  {u | (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
    (∀ v, u.2 v ∈ (extChartAt (𝓡 n) (e v)).target) ∧
    Function.Injective (fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)) ∧
    Function.Injective fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)}

/-- The coefficient in the charts at `(c, e)`, weighted by the partitions of unity, of the form
`F` at the configuration with coordinates `u`. -/
def configurationIntegrand (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (c : Fin k → M) (e : Fin m → N)
    (u : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → EuclideanSpace ℝ (Fin n))) : ℂ :=
  let x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
  let y := fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
  ((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
      configurationSign oM oN c x e y : ℝ) : ℂ) * F x y (configurationFrame c x e y)

/-- The values `F` are those of a form of top degree which is absolutely integrable over the
configurations of `k` distinct points of `M` and `m` distinct points of `N`: in every product of
charts of the partitions of unity its weighted coefficient is Lebesgue integrable.

See more: cmr-perturbative-quantum-gauge p.50
Convention: wider than the source, whose forms, those of Feynman graphs, are smooth on the compactified space and integrable; the compactification enters by its open dense part, the configurations of distinct points; any compact manifolds of dimensions `n + 1`, `n`. -/
def IsConfigurationIntegrable (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) : Prop :=
  IsConfigurationForm F ∧ ∀ (c : Fin k → M) (e : Fin m → N),
    IntegrableOn (configurationIntegrand oM oN F c e) (configurationTarget c e)

/-- The integral of the absolutely integrable form of top degree `F` over the configurations of `k`
distinct points of `M` and `m` distinct points of `N`, oriented as the product `M^k × N^m` in this
order of the factors.  It is computed with the partitions of unity of `Manifold.chartPartition` and
Lebesgue measure in the coordinates.  It is zero by default if `F` is not integrable.

See more: cmr-perturbative-quantum-gauge p.50
Convention: over the open dense part of the compactification, for absolutely integrable forms (else 0, a default); any compact manifolds of dimensions `n + 1`, `n`: in the source `N` is the boundary, for points of a part of it the form vanishes elsewhere; oriented as `M^k × N^m` in this order. -/
def configurationIntegral (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) : ℂ :=
  open Classical in
  if IsConfigurationIntegrable oM oN F then
    ∑ᶠ ce : (Fin k → M) × (Fin m → N),
      ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u
  else 0

end BVBFV
