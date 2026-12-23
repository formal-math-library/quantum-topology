/-
The metric space of a connected hyperbolic manifold.
-/
import Canon.Agreement.Mostow.ManifoldLinks
import Canon.Lemmas.Hyperbolic.PathDistanceTopology

/-!
# The metric space of a connected hyperbolic manifold

The distance given by the lengths of paths makes a connected hyperbolic manifold a metric space
whose topology is the one of the manifold.

## Main definitions

* `RefAgreement.Mostow.structureMetricSpace S`

## Main results

* `RefAgreement.Mostow.completeSpace_structureMetricSpace_iff`: completeness for it is completeness
  for the distance of the paths.
-/

noncomputable section

namespace RefAgreement.Mostow

/-- A connected hyperbolic manifold as a metric space: the distance of two points is the infimum
of the lengths of the paths that join them, measured in the charts by the distance of hyperbolic
space, and the topology is that of the manifold.

See more: standard textbooks
Convention: curvature is -1; the topology is the given one, which equals the one of the distance; the manifold is connected, so every distance is finite.
-/
@[reducible]
def structureMetricSpace {d : ℕ} {M : Type*} [t : TopologicalSpace M] [ConnectedSpace M]
    (S : Hyperbolic.ManifoldStructure d M) : MetricSpace M :=
  let m : PseudoMetricSpace M :=
    PseudoMetricSpace.replaceTopology
      (m := (inferInstance : PseudoMetricSpace S.Metrized))
      (H := TopologicalSpace.ext_nhds fun x => (S.nhds_metrized_eq x).symm)
  have : T0Space M := @T1Space.t0Space M t (@T2Space.t1Space M t S.t2Space)
  @MetricSpace.ofT0PseudoMetricSpace M m this

/-- Completeness of the metric space of a hyperbolic manifold is completeness for the distance
of the paths. -/
theorem completeSpace_structureMetricSpace_iff {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] (S : Hyperbolic.ManifoldStructure d M) :
    @CompleteSpace M (structureMetricSpace S).toPseudoMetricSpace.toUniformSpace ↔
      CompleteSpace S.Metrized := by
  rw [show (structureMetricSpace S).toPseudoMetricSpace.toUniformSpace =
    (S.instPseudoEMetricSpace).toUniformSpace from UniformSpace.ext rfl]
  rfl

end RefAgreement.Mostow

end
