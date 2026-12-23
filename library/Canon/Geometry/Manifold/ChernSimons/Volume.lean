import Canon.AlgebraicTopology.HQFT.XManifold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Integration of top forms over oriented manifolds

* `ChernSimons.OrientedVolumeN`: a nowhere-vanishing top form positive on an oriented manifold,
  with the measure of its density.
* `ChernSimons.OrientedVolumeN.integral`: the integral of a top form over the oriented manifold.
-/

open MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

/-- A positive density on the oriented manifold `(M, o)` given by a volume form, with its measure: a
top form `ν` that is positive for the orientation `o`, so vanishes nowhere, and is continuous in
every chart, and the measure `μ = |ν|` of the density, which in every chart is Lebesgue measure
times `|ν(∂₁, …, ∂ₙ)|`.

Convention: of the Chern–Simons page this is the part `M` oriented with `∫_M`, not the invariant: any volume form does, the integral not depending on it; `ν` continuous, not smooth, suffices; `o` is a sign for each preferred chart; boundary and non-compact `M` are allowed.

See more: kirillov-jr-lie-groups-lie-algebras p.46 -/
structure OrientedVolumeN (n : ℕ) {HM : Type*} [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] [MeasurableSpace M]
    (o : HQFT.ManifoldOrientation IM M) where
  /-- The measure `|ν|` of the density. -/
  μ : Measure M
  /-- The volume form. -/
  ν : ∀ x : M, TangentSpace IM x [⋀^Fin n]→L[ℝ] ℝ
  /-- The form is positive for the orientation. -/
  pos (x : M) : 0 < ((o.sign x : ℤ) : ℝ) * ν x fun i ↦ EuclideanSpace.single i 1
  /-- In the chart at `x` the measure is the absolute value of the form. -/
  map_chart (x : M) : (μ.restrict (chartAt HM x).source).map (extChartAt IM x) =
    (volume.restrict (extChartAt IM x).target).withDensity fun y ↦ ENNReal.ofReal |ν
      ((extChartAt IM x).symm y) fun i ↦ tangentCoordChange IM x ((extChartAt IM x).symm y)
        ((extChartAt IM x).symm y) (EuclideanSpace.single i 1)|
  /-- The form is continuous in the chart at `x`. -/
  continuousOn_chart (x : M) : ContinuousOn (fun y ↦ ν ((extChartAt IM x).symm y)
    fun i ↦ tangentCoordChange IM x ((extChartAt IM x).symm y) ((extChartAt IM x).symm y)
      (EuclideanSpace.single i 1)) (extChartAt IM x).target

/-- The integral `∫_M ω` of a top form over the oriented manifold `(M, o)`, computed with an
oriented volume: writing `ω = g ν`, it is `∫ g dμ`. The function `g` is the ratio of `ω` to `ν` on
the frame of the preferred chart at each point; for an alternating `ω` every frame gives the same
ratio.

Convention: this is the page's `∫_M`, not the invariant built with it; `f` is a top form given on frames, values in a normed space; the frame read is harmless for alternating `f`, others are a default; the value is `0` off integrable forms, as for Bochner's integral.

See more: fht-consistent-orientation-moduli p.7
See more: kirillov-jr-lie-groups-lie-algebras p.46 -/
def OrientedVolumeN.integral {n : ℕ} {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] [MeasurableSpace M]
    {o : HQFT.ManifoldOrientation IM M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : OrientedVolumeN n IM M o) (f : ∀ x : M, (Fin n → TangentSpace IM x) → E) : E :=
  ∫ x, (V.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ • f x (fun i ↦ EuclideanSpace.single i 1) ∂V.μ

end ChernSimons
