/-
The proof of the exponential decay of instantons on a half cylinder.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder.Statements
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Assembly
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.LieFrame
import Canon.Lemmas.Gauge.HalfCylinder.TemporalCurvature

/-!
# Proof of the exponential decay of instantons

A temporal gauge turns the instanton into a flow of connections on the three-manifold, whose
velocity decays exponentially by the gap of the acyclic flat connections.
-/

open Bundle
open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace Gauge.MatrixBundle.HalfCylinderConnection

universe u w

/-- **Exponential decay of instantons.**

Route: temporal gauge, which keeps anti-self-duality and energy (`exists_temporal_of_antiSelfDual`),
then finitely many coordinate systems (`Gauge.CylinderDecay.exists_charts`); the limit there is
glued to a flat connection of the bundle (`Gauge.CylinderDecay.exists_flat_limit`).
Departures from Donaldson's argument: small curvature at infinity comes from ε-regularity by the
Bernstein method and the maximum principle
(`Gauge.CylinderDecay.Model.IsFlow.eventually_norm_curv_le`) instead of elliptic bootstrapping;
the compactness of nearly flat connections uses axial gauges on boxes in place of Uhlenbeck's
gauge fixing (`Gauge.CylinderDecay.Model.exists_subseq_presents`); the spectral gap is proved by
gluing primitives on boxes and Stokes' formula, with no Hodge theory
(`Gauge.CylinderDecay.Model.exists_gap_of_isAcyclic`,
`Gauge.CylinderDecay.Model.exists_uniform_gap`).  Exponential decay comes from the differential
inequality for the square norm of the velocity on the slices
(`Gauge.CylinderDecay.Model.IsFlow.exists_l2_decay_of_gap`), and all derivatives follow by
interpolation with one rate (`Gauge.CylinderDecay.Model.IsFlow.exists_limit_of_l2_decay`). -/
theorem exponential_decay_of_instantons_proved {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) :
    (∀ P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ ρ : P.Connection, ρ.IsFlat → Subsingleton (ρ.twistedCohomology 1)) →
      ∀ A : HalfCylinderConnection P, A.IsAntiSelfDual g o → A.energy g < (⊤ : ℝ≥0∞) →
        ∃ (A' : HalfCylinderConnection P) (ρ : P.Connection),
          ρ.IsFlat ∧ A.GaugeEquivalent A' ∧ A'.ConvergesExponentially ρ) ∧
    (∀ P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      (∀ ρ : P.Connection, ρ.IsFlat → Subsingleton (ρ.twistedCohomology 1)) →
      ∀ A : HalfCylinderConnection P, A.IsAntiSelfDual g o → A.energy g < (⊤ : ℝ≥0∞) →
        ∃ (A' : HalfCylinderConnection P) (ρ : P.Connection),
          ρ.IsFlat ∧ A.GaugeEquivalent A' ∧ A'.ConvergesExponentially ρ) := by
  refine ⟨fun P hP A hA hE => ?_, fun P hP A hA hE => ?_⟩
  · obtain ⟨A', hAA', h0, hA', hE'⟩ := A.exists_temporal_of_antiSelfDual g hA
    obtain ⟨ρ, hρ, hconv⟩ :=
      CylinderDecay.exists_flat_limit CylinderDecay.suTwoLieFrame g o hP h0 hA' (hE'.trans_lt hE)
    exact ⟨A', ρ, hρ, hAA', hconv⟩
  · obtain ⟨A', hAA', h0, hA', hE'⟩ := A.exists_temporal_of_antiSelfDual g hA
    obtain ⟨ρ, hρ, hconv⟩ :=
      CylinderDecay.exists_flat_limit CylinderDecay.soThreeLieFrame g o hP h0 hA' (hE'.trans_lt hE)
    exact ⟨A', ρ, hρ, hAA', hconv⟩

end Gauge.MatrixBundle.HalfCylinderConnection
