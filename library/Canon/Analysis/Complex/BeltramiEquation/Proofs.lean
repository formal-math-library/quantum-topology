/-
Proof of the measurable Riemann mapping theorem.
-/
import Canon.Analysis.Complex.BeltramiEquation.Statements
import Canon.Lemmas.MeasurableRiemannMapping.Solution

/-!
# Proof of the measurable Riemann mapping theorem
-/

open MeasureTheory
open scoped ENNReal

-- with the imports of the proof these structures on `ℂ` would be found through its C⋆-algebra
-- structure, and the type would differ from that of the statement
attribute [local instance high] NormedField.toNormedCommRing NormedCommRing.toNormedRing
  InnerProductSpace.toNormedSpace

namespace Complex

/-- The measurable Riemann mapping theorem.

Route: no proof is at hand in the sources; this one avoids the Calderón–Zygmund estimate of
Ahlfors and Bers. Smoothed coefficients are solved in `L²` with isothermal coordinates; the
length–area bound gives normal families, whose limits are weak solutions
(`MeasurableRiemann.exists_subseq_solution`) and are unique, so that holomorphic dependence
passes to the limit (`MeasurableRiemann.exists_differentiableOn_solution`). -/
theorem measurableRiemannMapping_proved :
    (∀ μ : ℂ → ℂ, AEMeasurable μ volume → eLpNormEssSup μ volume < 1 →
      ∃! f : OnePoint ℂ ≃ₜ OnePoint ℂ, IsNormalisedBeltramiHomeomorph μ f) ∧
    ∀ (Λ : Set ℂ) (m : ℂ → Lp ℂ ∞ (volume : Measure ℂ)) (F : ℂ → OnePoint ℂ ≃ₜ OnePoint ℂ),
      IsOpen Λ → DifferentiableOn ℂ m Λ → (∀ t ∈ Λ, ‖m t‖ < 1) →
      (∀ t ∈ Λ, IsNormalisedBeltramiHomeomorph (m t : ℂ → ℂ) (F t)) →
      ∀ z : ℂ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Λ ∧
        ∀ t ∈ Λ, F t (z : OnePoint ℂ) = (h t : OnePoint ℂ) :=
  ⟨fun _ hm hμ => MeasurableRiemann.existsUnique_solution hm hμ,
    fun _ _ _ hΛ hm h1 hF z =>
      MeasurableRiemann.exists_differentiableOn_solution hΛ hm h1 hF z⟩

end Complex
