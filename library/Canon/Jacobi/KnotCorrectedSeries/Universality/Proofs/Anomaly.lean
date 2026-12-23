/-
Proof that an anomaly corrects the series of configuration space integrals.
-/
import Canon.Jacobi.KnotCorrectedSeries.Universality.Statements
import Canon.Lemmas.Jacobi.Invariance.Clauses
import Canon.Lemmas.Jacobi.Invariance.Isotopy

/-!
# The anomaly correction: the proof

* `Jacobi.exists_anomaly_knotConfigurationSeries_proved`
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

/-- **The anomaly correction makes the Bott–Taubes series an isotopy invariant.**

Route: the proof of Bott and Taubes that the source recalls before the statement, with half their
anomaly as the series. On the compactified configurations the formula of Stokes gives the derivative
of an integral along an isotopy as a sum over faces (`Invariance.hasDerivAt_faces`). Where two
vertices run together the faces cancel by IHX and STU (`Invariance.Face.sum_ihx_density_eq_zero`,
`Invariance.sum_stu_faceValue`), the anomalous faces give the anomaly
(`Invariance.setIntegral_anomalousFace`), and the others vanish
(`Invariance.faceValue_eq_zero_of_three_le`, `Invariance.EdgeChart.flux_eq_zero_of_pole`); together
this is `Invariance.hasDerivAt_knotConfigurationTerm`. Departures: the source's own proof glues the
faces and takes the degree of a map, which is not used here; the derivative replaces the integration
over the interval of the isotopy, and the equation is solved termwise
(`Invariance.eq_exp_smul_mul_of_flow`); the integrals converge by finitely many sectors
(`Convergence.integrableOn_density`), not by the compactness. -/
theorem exists_anomaly_knotConfigurationSeries_proved :
    (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t s : ℕ)
      (D : Diagram (Fin t) (Fin s)), D.IsLoopFree →
      (∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) ∧
        ∫ c in D.knotConfigurationDomain (K 0), D.knotConfigurationDensity T (K 0) c =
          D.knotConfigurationIntegral (K 0)) ∧
      ∀ v : Fin t,
        (D.reverseVertex v).knotConfigurationIntegral (K 0) • (D.reverseVertex v).closedClass ℝ =
          D.knotConfigurationIntegral (K 0) • D.closedClass ℝ) ∧
    ∃ α : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle),
      GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 0 α
        = 0 ∧
      (∀ n : ℕ,
        GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n α ∈
          primitiveFiltration ℝ n (2 * n)) ∧
      ∀ K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K₀.IsotopicB K₁ →
          knotConfigurationSeries ℝ K₁ =
            GradedCompletion.exp ((gaussSelfLinking K₁ - gaussSelfLinking K₀) • α) *
              knotConfigurationSeries ℝ K₀ ∧
          GradedCompletion.exp (-gaussSelfLinking K₁ • α) * knotConfigurationSeries ℝ K₁ =
            GradedCompletion.exp (-gaussSelfLinking K₀ • α) * knotConfigurationSeries ℝ K₀ := by
  refine ⟨fun K _ _ D hD => Invariance.knotConfiguration_clauses K D hD,
    (1 / 2 : ℝ) • bottTaubesAnomaly ℝ, ?_,
    Invariance.half_bottTaubesAnomaly_mem_primitiveFiltration, fun K₀ K₁ h => ?_⟩
  · rw [map_smul, Invariance.component_zero_bottTaubesAnomaly, smul_zero]
  have hflow := Invariance.knotConfigurationSeries_eq_exp_mul h
  have h0 : ∀ c : ℝ, GradedCompletion.component
      (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 0
      (c • (1 / 2 : ℝ) • bottTaubesAnomaly ℝ) = 0 := fun c => by
    rw [map_smul, map_smul, Invariance.component_zero_bottTaubesAnomaly, smul_zero, smul_zero]
  refine ⟨hflow, ?_⟩
  rw [hflow, ← mul_assoc, ← GradedCompletion.exp_add (h0 _) (h0 _) (Commute.all _ _), ← add_smul]
  congr 3
  ring

end Jacobi
