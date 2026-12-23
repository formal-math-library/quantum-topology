/-
The Gauss linking integral under a shift of the parameter and under a multiple covering of one of
the two curves.
-/
import Canon.Lemmas.Analysis.GaussLinking.Symmetry

/-!
# The Gauss linking integral and coverings of a curve

* `GaussLinking.gaussLinking_comp_add_right`: shifting the parameter of the second curve does not
  change the Gauss linking integral.
* `GaussLinking.gaussLinking_comp_int_mul_right`: running the second curve `k` times multiplies the
  Gauss linking integral by `k`.
-/

open MeasureTheory Set

noncomputable section

namespace GaussLinking

/-- The Gauss integrand is linear in its second argument. -/
theorem gaussIntegrand_smul_right (ω : ℝ) (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand a (ω • b) d = ω * gaussIntegrand a b d := by
  have h : det3 a (ω • b) d = ω * det3 a b d := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [gaussIntegrand, gaussIntegrand, h, mul_div_assoc]

/-- Shifting the parameter of the second curve, which is periodic, does not change the Gauss
linking integral. -/
theorem gaussLinking_comp_add_right {T : ℝ} (c₁ : ℝ → ℝ × ℝ × ℝ) {c₂ : ℝ → ℝ × ℝ × ℝ}
    (hp : Function.Periodic c₂ T) (a : ℝ) :
    gaussLinking T c₁ (fun t => c₂ (t + a)) = gaussLinking T c₁ c₂ := by
  have hd : Function.Periodic (deriv c₂) T := periodic_deriv hp
  unfold gaussLinking
  refine intervalIntegral.integral_congr fun s _ => ?_
  set g : ℝ → ℝ := fun t => gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) with hg
  have hgp : Function.Periodic g T := by
    intro t
    simp only [hg, hd t, hp t]
  have e₁ : ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (fun t => c₂ (t + a)) t)
      (c₁ s - c₂ (t + a)) = ∫ t in (0:ℝ)..T, g (t + a) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg, deriv_comp_add_const]
  rw [e₁, intervalIntegral.integral_comp_add_right, zero_add]
  have := hgp.intervalIntegral_add_eq a 0
  simpa [add_comm] using this

/-- Running the second curve `k` times, for an integer `k`, multiplies the Gauss linking integral
by `k`.  The curves are continuously differentiable and disjoint, and the second one is
periodic. -/
theorem gaussLinking_comp_int_mul_right {T : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hp : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t) (k : ℤ) :
    gaussLinking T c₁ (fun t => c₂ (k * t)) = k * gaussLinking T c₁ c₂ := by
  have hd : Function.Periodic (deriv c₂) T := periodic_deriv hp
  have hcont := continuous_gaussIntegrand_of_contDiff h₁ h₂ hne
  unfold gaussLinking
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  set g : ℝ → ℝ := fun t => gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) with hg
  have hgc : Continuous g := hcont.comp (Continuous.prodMk_right s)
  have hgp : Function.Periodic g T := by
    intro t
    simp only [hg, hd t, hp t]
  have e₁ : ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (fun t => c₂ (k * t)) t)
      (c₁ s - c₂ (k * t)) = ∫ t in (0:ℝ)..T, (k : ℝ) * g (k * t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg, deriv_comp_mul_left, gaussIntegrand_smul_right]
  show ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (fun t => c₂ (k * t)) t)
      (c₁ s - c₂ (k * t)) = (k : ℝ) * ∫ t in (0:ℝ)..T, g t
  rw [e₁, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
    mul_zero]
  have h := hgp.intervalIntegral_add_zsmul_eq k 0 fun t₁ t₂ => hgc.intervalIntegrable t₁ t₂
  simpa [zsmul_eq_mul] using h

end GaussLinking
