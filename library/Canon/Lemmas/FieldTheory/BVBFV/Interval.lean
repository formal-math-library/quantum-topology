/-
The unit interval as a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The unit interval as a polarised manifold

The boundary of `[0, 1]` is the negative point `0` and the positive point `1`; any part of it may
carry the `A`-representation.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalModel

open Manifold

/-- The two end points. -/
abbrev Ends : Type :=
  EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The end points in the interval. -/
def endMap : Ends → unitInterval :=
  Sum.elim (fun _ => 0) (fun _ => 1)

instance : CompactSpace (EuclideanSpace ℝ (Fin 0)) :=
  ⟨(Set.toFinite _).isCompact⟩

instance : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) :=
  Subsingleton.discreteTopology

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The unit interval with the `A`-representation on the ends in `s`. -/
def interval (s : Set Ends) : PolarisedManifold 0 where
  M := unitInterval
  orientation := Orientation.icc 0 1
  N := Ends
  boundaryOrientation := (-Orientation.euclidean 0).sum (Orientation.euclidean 0)
  incl := endMap
  smooth_incl := ContMDiff.sumElim contMDiff_const contMDiff_const
  isBoundary := Orientation.isBoundary_endpoints_icc 0 1 rfl rfl
  aPart := s
  isClopen_aPart := isClopen_discrete s

end BVBFV.IntervalModel

end
