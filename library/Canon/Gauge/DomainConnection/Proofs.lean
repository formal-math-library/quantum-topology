/-
The proof of Uhlenbeck's gauge fixing theorem on the four-ball.
-/
import Canon.Gauge.DomainConnection.Statements
import Canon.Lemmas.Gauge.Uhlenbeck.Continuity
import Canon.Lemmas.Gauge.Uhlenbeck.DomainGroups
import Canon.Lemmas.Gauge.Uhlenbeck.Groups

/-!
# Proof of Uhlenbeck gauge fixing

The theorem is proved by a continuity method on the flat four-torus, applied to the two gauge
groups inside complex matrices.
-/

open Metric
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace Gauge.DomainConnection

/-- **Uhlenbeck gauge fixing.**

Route: departs from Uhlenbeck's boundary value problem and from Donaldson–Kronheimer's passage to
the four-sphere.  The connection is extended off the ball, pulled back by a folding map and cut
off, so that it becomes a path of connections on the flat four-torus with small curvature
(`Gauge.Uhlenbeck.exists_torusFamily`).  A priori bound: `Gauge.Uhlenbeck.exists_apriori`;
regularity: `Gauge.Uhlenbeck.exists_sobolev_four_le`; openness, by a contraction in Wiener
algebras: `Gauge.Uhlenbeck.exists_local_slice`; the continuity method, with a step of uniform
size in place of a compactness argument: `Gauge.Uhlenbeck.hasCoulombGauge`; vanishing curvature
is treated by parallel transport along rays.  The groups enter through
`Gauge.Uhlenbeck.gaugeGroup_specialUnitaryGroup` and
`Gauge.Uhlenbeck.gaugeGroup_map_specialOrthogonalGroup_three`. -/
theorem uhlenbeck_gauge_fixing_proved :
    (∃ ε C : ℝ≥0, 0 < ε ∧ 0 < C ∧
      ∀ A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ)
          (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        A.curvatureL2Norm < (ε : ℝ≥0∞) →
          ∃ a : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ)
              (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
            A.GaugeEquivalentOn a ∧ a.IsCoulombGauge ∧
              a.sobolevNorm ≤ (C : ℝ≥0∞) * A.curvatureL2Norm) ∧
    (∃ ε C : ℝ≥0, 0 < ε ∧ 0 < C ∧
      ∀ A : DomainConnection (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
          (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        A.curvatureL2Norm < (ε : ℝ≥0∞) →
          ∃ a : DomainConnection (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
              (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
            A.GaugeEquivalentOn a ∧ a.IsCoulombGauge ∧
              a.sobolevNorm ≤ (C : ℝ≥0∞) * A.curvatureL2Norm) :=
  ⟨Uhlenbeck.exists_coulomb_specialUnitary
      (Uhlenbeck.hasCoulombGauge (Uhlenbeck.gaugeGroup_specialUnitaryGroup (Fin 2))),
    Uhlenbeck.exists_coulomb_specialOrthogonal
      (Uhlenbeck.hasCoulombGauge Uhlenbeck.gaugeGroup_map_specialOrthogonalGroup_three)⟩

end Gauge.DomainConnection
