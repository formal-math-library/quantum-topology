/-
The orthoscheme complex of the braid group is CAT(0) when it is so locally.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.CoveringSection
import Canon.Lemmas.Braid.OrthoschemeComplex.Proper
import Canon.Lemmas.Geometry.CATZero.CartanHadamard
import Canon.Lemmas.Geometry.CATZero.Comparison

/-!
# From balls to the whole orthoscheme complex of the braid group

The complex is a proper geodesic metric space and its coverings have sections. So it is CAT(0)
as soon as each of its points has a ball with the midpoint inequality.

## Main definitions

* `Braid.OrthoschemeComplex.metricSpace n`: the complex as a metric space with real distances.

## Main results

* `Braid.OrthoschemeComplex.hasGeodesics`, `Braid.OrthoschemeComplex.properSpace`.
* `Braid.OrthoschemeComplex.isCATZero_of_forall_isCATZeroSet_ball`: the local-to-global step.
-/

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

/-- The orthoscheme complex as a metric space, all distances being finite. -/
noncomputable abbrev metricSpace (n : ℕ) : MetricSpace (OrthoschemeComplex n) where
  toPseudoMetricSpace :=
    PseudoEMetricSpace.toPseudoMetricSpace fun p q => (edist_lt_top p q).ne
  eq_of_dist_eq_zero {p q} h := eq_of_edist_eq_zero <| by
    let := PseudoEMetricSpace.toPseudoMetricSpace
      fun p q : OrthoschemeComplex n => (edist_lt_top p q).ne
    rw [edist_dist, h, ENNReal.ofReal_zero]

attribute [local instance] metricSpace

/-- Closed balls are compact. -/
theorem properSpace : ProperSpace (OrthoschemeComplex n) :=
  .of_isCompact_closedBall_of_le 0 fun p R hR => by
    rw [← Metric.closedEBall_ofReal hR]
    exact isCompact_closedEBall p R

/-- The complex is a geodesic space. -/
theorem hasGeodesics : Metric.HasGeodesics (OrthoschemeComplex n) :=
  haveI := properSpace (n := n)
  Metric.hasGeodesics_of_approx fun y z ε hε => by
    have hh : 0 ≤ dist y z / 2 + ε := by positivity
    obtain ⟨m, h1, h2⟩ := exists_edist_le_edist_le (p := y) (q := z) hh hh (by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    exact ⟨m, (edist_le_ofReal hh).1 h1, (edist_le_ofReal hh).1 h2⟩

/-- **Local to global.** The complex is CAT(0) when each of its points has a ball with the
midpoint inequality. -/
theorem isCATZero_of_forall_isCATZeroSet_ball
    (h : ∀ p : OrthoschemeComplex n, ∃ r > 0, Metric.IsCATZeroSet (Metric.ball p r)) :
    EMetric.IsCATZero (OrthoschemeComplex n) :=
  haveI := properSpace (n := n)
  (Metric.isCATZeroSet_univ_of_sections h (fun _ hp e => exists_continuous_section hp e)
    hasGeodesics).isCATZero hasGeodesics

end Braid.OrthoschemeComplex
