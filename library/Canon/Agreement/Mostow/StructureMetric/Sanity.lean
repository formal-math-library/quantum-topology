/-
Tests for the metric space of a connected hyperbolic manifold.
-/
import Canon.Agreement.Mostow.StructureMetric
import Canon.Hyperbolic.ManifoldCompletion.Sanity
import Canon.Lemmas.Agreement.Mostow.PathDistanceValues
import Canon.Lemmas.Hyperbolic.GeometricNearness.Circle
import Canon.Lemmas.Hyperbolic.HorosphereRegion
import Canon.Lemmas.Hyperbolic.LineInterval

/-!
# Tests for the metric space of a connected hyperbolic manifold

Its distance is the distance of the paths and its topology is the given one; on hyperbolic space
it is the hyperbolic distance; the circle is then complete and an interval of the line is not.
On the circle the distance is that of the shorter arc, on the interval that of the logarithms of
the heights, and below a horosphere it exceeds the distance of the plane.
-/

namespace RefAgreement.Mostow.StructureMetricTests

open scoped ENNReal
open Hyperbolic

/-- The distance of two points in the metric space of the manifold. -/
noncomputable def metricDist {d : ℕ} {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (S : ManifoldStructure d M) (x y : M) : ℝ :=
  @dist M (structureMetricSpace S).toPseudoMetricSpace.toDist x y

/-- The topology of the metric space of the manifold. -/
@[reducible]
noncomputable def metricTopology {d : ℕ} {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (S : ManifoldStructure d M) : TopologicalSpace M :=
  (structureMetricSpace S).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Completeness of the metric space of the manifold. -/
def IsMetricComplete {d : ℕ} {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (S : ManifoldStructure d M) : Prop :=
  @CompleteSpace M (structureMetricSpace S).toPseudoMetricSpace.toUniformSpace

/-- The distance is the one of the paths. -/
theorem ofReal_dist_structureMetricSpace {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] (S : ManifoldStructure d M) (x y : M) :
    ENNReal.ofReal (metricDist S x y) = structureEDist S x y :=
  ENNReal.ofReal_toReal (S.pathEDist_ne_top x y)

/-- The topology is the one of the manifold. -/
theorem topology_structureMetricSpace {d : ℕ} {M : Type*} [t : TopologicalSpace M]
    [ConnectedSpace M] (S : ManifoldStructure d M) : metricTopology S = t :=
  rfl

/-- On hyperbolic space it is the hyperbolic distance. -/
theorem dist_selfStructure (n : ℕ) (x y : HalfSpaceModel n) :
    metricDist (M := Space (n + 1)) (Space.selfStructure (n + 1)) x y = dist x y := by
  refine (congrArg ENNReal.toReal ((ManifoldStructure.MetricCompletion.edist_of
    (Space.selfStructure (n + 1)) x y).symm.trans
    (ManifoldStructure.MetricCompletion.edist_of_selfStructure x y))).trans ?_
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- The circle of length 1 is a complete metric space. -/
theorem completeSpace_circle :
    haveI : ConnectedSpace (GeodesicCircle.manifold 1 one_pos).Carrier :=
      (GeodesicCircle.manifold 1 one_pos).2.1
    IsMetricComplete (GeodesicCircle.manifold 1 one_pos).hyperbolicStructure :=
  haveI : ConnectedSpace (GeodesicCircle.manifold 1 one_pos).Carrier :=
    (GeodesicCircle.manifold 1 one_pos).2.1
  (completeSpace_structureMetricSpace_iff _).2 (GeodesicCircle.manifold 1 one_pos).2.2.1

/-- An interval of the hyperbolic line is not complete. -/
theorem not_completeSpace_interval :
    haveI := LineInterval.connectedSpace
    ¬ IsMetricComplete LineInterval.hypStructure :=
  haveI := LineInterval.connectedSpace
  fun h => LineInterval.not_completeSpace ((completeSpace_structureMetricSpace_iff _).1 h)

/-- On the circle of length 1 the parameters `0` and `3 / 4` are `1 / 4` apart. -/
theorem dist_circle_three_quarters :
    haveI : ConnectedSpace (QuotientManifold (GeodesicCircle.group (1 : ℝ))) :=
      GeodesicCircle.connectedSpace
    metricDist (GeodesicCircle.hypStructure (L := 1) one_pos)
        (GeodesicCircle.proj 1 0) (GeodesicCircle.proj 1 (3 / 4)) = 1 / 4 := by
  have h := PathDistanceValues.pathEDist_proj_zero_three_quarters (L := 1) one_pos
  rw [show (3 * (1 : ℝ) / 4) = 3 / 4 by norm_num] at h
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal (by norm_num))

/-- On the interval of heights in `(1, 2)` it is the distance of the logarithms of the heights. -/
theorem dist_interval (x y : LineInterval.carrier) :
    haveI := LineInterval.connectedSpace
    metricDist LineInterval.hypStructure x y =
      |Real.log (x.1 : HalfSpaceModel 0).height - Real.log (y.1 : HalfSpaceModel 0).height| := by
  refine (congrArg ENNReal.toReal (PathDistanceValues.pathEDist_interval x y)).trans ?_
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]

/-- The part of the hyperbolic plane below height `1 / 2`. -/
def below : Set (Space 2) :=
  {p : HalfSpaceModel 1 | p.height < 1 / 2}

theorem isOpen_below : IsOpen below :=
  isOpen_lt HalfSpaceModel.continuous_height continuous_const

theorem connectedSpace_below : ConnectedSpace below :=
  HalfSpaceModel.connectedSpace_setOf_height_lt (n := 1) (c := 1 / 2) (by norm_num)

/-- The point `(a, 1 / 4)` below height `1 / 2`. -/
noncomputable def lowPoint (a : ℝ) : below :=
  ⟨HalfSpaceModel.planePoint a (1 / 4) (by norm_num), by
    change (HalfSpaceModel.planePoint a (1 / 4) (by norm_num)).height < 1 / 2
    rw [HalfSpaceModel.height_planePoint]
    norm_num⟩

/-- Below height `1 / 2` the points `(-8, 1 / 4)` and `(8, 1 / 4)` are at distance at least 16,
though their distance in the plane is less. -/
theorem le_dist_below :
    dist ((lowPoint (-8)).1 : HalfSpaceModel 1) (lowPoint 8).1 < 16 ∧
      16 ≤ @metricDist 2 below _ connectedSpace_below (Space.openStructure isOpen_below)
        (lowPoint (-8)) (lowPoint 8) := by
  have := connectedSpace_below
  refine ⟨HalfSpaceModel.dist_planePoint_lt, ?_⟩
  have h1 := HalfSpaceModel.edist_coord_le_pathEDist_ofLocalHomeomorph (n := 1)
    isOpen_below.isOpenEmbedding_subtypeVal.isLocalHomeomorph (fun p => le_of_lt p.2)
    (lowPoint (-8)) (lowPoint 8) 0
  simp only [lowPoint, HalfSpaceModel.planePoint_coe_zero] at h1
  refine le_trans ?_ (ENNReal.toReal_mono (ManifoldStructure.pathEDist_ne_top _ _ _) h1)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
  norm_num

end RefAgreement.Mostow.StructureMetricTests
