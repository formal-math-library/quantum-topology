/-
Framings of the operators of nearby fields on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbyTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport

/-!
# Framings of nearby fields

A border that frames the Fredholm operator of two fields on the triangle frames the operator of
every two fields near them in the sup norm, the second weighted, and that operator is Fredholm.

## Main results

* `FarFloer.Signs.IsTriangleField.exists_isFraming_near`: openness.
-/

open Set Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open ContinuousLinearMap (IsFredholm)
open scoped Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {A₀ B₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A framing frames the operators of nearby fields.** -/
theorem IsTriangleField.exists_isFraming_near (h₀ : IsTriangleField A₀ B₀)
    (hL : (triangleFieldMap d A₀ B₀).IsFredholm) {f : StripBorder d}
    (hf : f.IsFraming (triangleFieldOperator A₀ B₀) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    ∃ η > 0, ∀ A B, IsTriangleField A B →
      (∀ p ∈ triangleStrip, ‖A p - A₀ p‖ ≤ η ∧ ‖triangleWeight p • (B p - B₀ p)‖ ≤ η) →
      (triangleFieldMap d A B).IsFredholm ∧ f.IsFraming (triangleFieldOperator A B)
        (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_triangleFieldMap_sub_le d
  have hR := h₀.realises_triangleFieldMap hL
  obtain ⟨ℓ, hℓ⟩ := (triangleSpaces d).exists_borderForms hf.2.1
  set e : Fin f.m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩
  set L₀ := triangleFieldMap d A₀ B₀
  have h0 := ((triangleSpaces d).isFraming_iff hR hL f hf.1 hf.2.1 ℓ hℓ).1 hf
  have hopen : ∀ᶠ L : TriangleW d →L[ℝ] TriangleE d in 𝓝 L₀,
      Function.Bijective (bordered L e ℓ f.M) := by
    filter_upwards [(continuous_bordered e ℓ f.M).continuousAt.eventually
      ((ContinuousLinearEquiv.isOpen (E := TriangleW d × (Fin f.m → ℝ))
        (F := TriangleE d × (Fin f.n → ℝ)) (𝕜 := ℝ)).mem_nhds
          ⟨ContinuousLinearEquiv.ofBijective (bordered L₀ e ℓ f.M)
            (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
            ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)] with L hL'
    obtain ⟨u, hu⟩ := hL'
    rw [show bordered L e ℓ f.M = _ from hu.symm]
    exact u.bijective
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ L : TriangleW d →L[ℝ] TriangleE d in
      @nhds _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace L₀,
        Function.Bijective (bordered L e ℓ f.M) from hopen)
  refine ⟨ρ / (2 * M), by positivity, fun A B h hclose => ?_⟩
  have hdist : dist (triangleFieldMap d A B) L₀ < ρ := by
    refine (dist_eq_norm (triangleFieldMap d A B) L₀).trans_lt
      ((hM h h₀ (by positivity) hclose).trans_lt ?_)
    rw [show M * (ρ / (2 * M)) = ρ / 2 by field_simp]
    linarith
  have hbij := hball hdist
  have hLf : IsFredholm (triangleFieldMap d A B) := isFredholm_of_bordered hbij
  exact ⟨hLf, ((triangleSpaces d).isFraming_iff (h.realises_triangleFieldMap hLf) hLf f hf.1
    hf.2.1 ℓ hℓ).2 hbij⟩

end FarFloer.Signs

end
