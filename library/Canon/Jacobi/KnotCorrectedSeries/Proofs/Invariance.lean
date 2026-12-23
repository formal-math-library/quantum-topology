/-
Proof of the invariance of the series of a knot corrected by the anomaly.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Lemmas.Jacobi.Invariance.Clauses
import Canon.Lemmas.Jacobi.Invariance.Isotopy

/-!
# The corrected series is an invariant of isotopy: the proof

* `Jacobi.anomalyCorrectedSeries_eq_of_isotopicB_proved`
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

/-- **The anomaly-corrected Bott–Taubes series is an invariant of isotopy.**

Route: the published one.  The integrals on a knot converge by the theorem of Bott and Taubes
(`Convergence.integrableOn_density`, in `Invariance.knotConfiguration_clauses`), those on lines as
faces of such configurations (`Invariance.anomaly_clause`).  On the compactified configurations the
formula of Stokes gives the derivative of an integral along an isotopy as a sum over faces
(`Invariance.hasDerivAt_faces`).  Where two vertices run together the faces cancel by IHX and STU
(`Invariance.Face.sum_ihx_density_eq_zero`, `Invariance.sum_stu_faceValue`), those at infinity and
the hidden ones vanish (`Invariance.EdgeChart.flux_eq_zero_of_pole`,
`Invariance.faceValue_eq_zero_of_three_le`), and the anomalous ones give the anomaly times the
series (`Invariance.setIntegral_anomalousFace`, `Invariance.sum_components_eq`).  Departures: the
integrals converge by finitely many sectors, not by the compactness; the faces are computed in
charts of the compactification as screens with a gauge; and the derivative in the parameter of the
isotopy replaces the integration over the interval, the differential equation being solved termwise
(`Invariance.eq_exp_smul_mul_of_flow`). -/
theorem anomalyCorrectedSeries_eq_of_isotopicB_proved :
    (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t s : ℕ)
      (D : Diagram (Fin t) (Fin s)), D.IsLoopFree →
      (∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) ∧
        ∫ c in D.knotConfigurationDomain (K 0), D.knotConfigurationDensity T (K 0) c =
          D.knotConfigurationIntegral (K 0)) ∧
      ∀ v : Fin t,
        (D.reverseVertex v).knotConfigurationIntegral (K 0) • (D.reverseVertex v).closedClass ℝ =
          D.knotConfigurationIntegral (K 0) • D.closedClass ℝ) ∧
    (∀ (t m : ℕ) (D : Diagram (Fin t) (Fin (m + 2))), D.IsLoopFree →
      IntegrableOn D.anomalyDensity D.anomalyDomain) ∧
    ∀ K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.IsotopicB K₁ →
        anomalyCorrectedSeries ℝ K₀ = anomalyCorrectedSeries ℝ K₁ ∧
        (gaussSelfLinking K₀ = 0 → gaussSelfLinking K₁ = 0 →
          knotConfigurationSeries ℝ K₀ = knotConfigurationSeries ℝ K₁) :=
  ⟨fun K _ _ D hD => Invariance.knotConfiguration_clauses K D hD,
    fun _ _ D hD => Invariance.anomaly_clause D hD, fun _ _ h =>
      ⟨Invariance.correctByAnomaly_eq_of_flow (Invariance.knotConfigurationSeries_eq_exp_mul h),
        fun h₀ h₁ => Invariance.eq_of_flow_of_eq (Invariance.knotConfigurationSeries_eq_exp_mul h)
          (h₀.trans h₁.symm)⟩⟩

end Jacobi
