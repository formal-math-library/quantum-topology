/-
The equation on the punctured strip at one parameter: strict derivative and point forms.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections

/-!
# The equation at one parameter

The equation of sections on the strip with one puncture has at a section well inside the ball the
linearisation of its coefficients as strict derivative; forms at points are continuous on
sections; a section is determined by its values.

## Main results

* `FarFloer.Signs.exists_pointForm`: the form at a point.
* `FarFloer.Signs.eq_of_eqOn_rep`: sections with equal values.
* `FarFloer.Signs.hasStrictFDerivAt_slice`: the strict derivative.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open scoped ENNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

/-- The value of a form at a point is a continuous form on the sections. -/
theorem exists_pointForm (hp : 2 < p) (hp' : p ≠ ⊤) (q : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ∃ g : PuncturedSections d hC p →L[ℝ] ℝ, ∀ ξ, g ξ = ℓ (rep ξ q) := by
  obtain ⟨K, -, hK⟩ := Punctured.exists_norm_rep_le (d := d) (hC := hC) hp hp'
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ξ => ℓ (rep ξ q)
      map_add' := fun ξ η => by rw [map_add, Pi.add_apply, map_add]
      map_smul' := fun a ξ => by simp } (‖ℓ‖ * K) fun ξ => ?_, fun ξ => rfl⟩
  rw [mul_assoc]
  exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK ξ q) (norm_nonneg _))

/-- Sections with equal values on the punctured strip are equal. -/
theorem eq_of_eqOn_rep (hp : 2 < p) (hp' : p ≠ ⊤) {ξ η : PuncturedSections d hC p}
    (h : EqOn (rep ξ) (rep η) (puncturedStrip C)) : ξ = η := by
  refine sub_eq_zero.1 (eq_zero_of_rep_ae hp hp' ?_)
  filter_upwards [ae_mem_puncturedStrip C] with x hx
  rw [map_sub, Pi.sub_apply, h hx, sub_self, Pi.zero_apply]

variable {ρ R : ℝ} {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))}
  {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))}
  {J : Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)}
  {c : Coefficients (puncturedMeasure C) p (Fin d → ℂ)}

/-- **The strict derivative of the equation.**  For coefficients of one puncture and a section
with values below the radius, the linearisation is the strict derivative of the equation. -/
theorem hasStrictFDerivAt_slice (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C = {0})
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R a b)
    (hJ : IsStoredJets J) (ha : ∀ x v, c.a x v = a x (0, v))
    (hb : ∀ x v, c.b x v = scaledZero C b x (0, v)) (hcρ : c.radius < ρ)
    {ξ : PuncturedSections d hC p} {r : ℝ} (hr : r < c.radius) (hξ : ∀ q, ‖rep ξ q‖ ≤ r)
    (h : c.InBall J ξ) :
    HasStrictFDerivAt (fun η => puncturedMap a b (0, η)) (c.deriv J h) ξ := by
  subst hC₁
  have hJ' : ∀ η : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      J.val η x = rep η x ∧
      J.ds η x = ((η : Lp (TR.Jet d) p (puncturedMeasure {0})) x).2.1 ∧
      J.dt η x = ((η : Lp (TR.Jet d) p (puncturedMeasure {0})) x).2.2 := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with x hx hr
    exact ⟨hx.1.trans hr, hx.2⟩
  have hd : HasFDerivAt (fun η => puncturedMap a b (0, η)) (c.deriv J h) ξ :=
    hasFDerivAt_puncturedMap_slice hJ' ha hb h (sub_pos.2 hr)
      ((hJ' ξ).mono fun x hx => by rw [hx.1]; linarith [hξ x])
  have hmem : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain univ ρ :=
    ⟨mem_univ _, r, hr.trans hcρ, hξ⟩
  have hs : ContDiffAt ℝ ∞ (fun η => puncturedMap (p := p) (hC := hC) a b (0, η)) ξ :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hmem)).comp ξ
      (contDiff_prodMk_right _).contDiffAt
  exact hd.fderiv ▸ hs.hasStrictFDerivAt (by simp)

end FarFloer.Signs
