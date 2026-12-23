/-
Uhlenbeck's gauge fixing theorem on the four-ball.
-/
import Canon.Gauge.DomainConnection
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Uhlenbeck gauge fixing

A connection with small curvature on the closed unit ball of `ℝ⁴` can be put in Coulomb gauge on
the open ball, with the connection form bounded by the curvature.
-/

open Metric
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace Gauge.DomainConnection

/-- **Uhlenbeck gauge fixing.**  For each of the groups `SU(2)` and `SO(3)` there are constants
`ε, C > 0` such that every smooth connection on the trivial bundle over the closed unit ball of
`ℝ⁴` whose curvature has `L²` norm less than `ε` is gauge equivalent over the open ball, by a
smooth gauge transformation, to a connection `d + a` with `d* a = 0` and with the `L²_1` norm of
`a` at most `C` times the `L²` norm of the curvature.

Catalogue: qt-thm-w-step-uhlenbeck-gauge-fixing -/
theorem uhlenbeck_gauge_fixing :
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
  sorry

end Gauge.DomainConnection
