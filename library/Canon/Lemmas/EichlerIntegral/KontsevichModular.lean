/-
Quantum modularity of the Kontsevich function.
-/
import Canon.Lemmas.EichlerIntegral.EtaFourier
import Canon.Lemmas.EichlerIntegral.KontsevichFunction
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Quantum modularity of the Kontsevich function

With the principal branch of the power, `φ(x) + (ix)^(-3/2) φ(-1/x)` at nonzero rationals `x` is
the restriction of one real-analytic function on `ℝ ∖ {0}`.

* `EichlerIntegral.exists_analytic_kontsevichPhi_add`.
-/

open Complex Filter Topology Set

namespace EichlerIntegral

/-- The weight `(ix)^(-3/2)` in terms of the weight `(-ix)^(-1/2)/x` and the sign of `x`. -/
theorem I_mul_cpow_eq {y : ℝ} (hy : y ≠ 0) :
    (I * (y : ℂ)) ^ (-(3 / 2) : ℂ) = -(Real.sign y : ℂ) * weight 1 (y : ℂ) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  have hI : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hy'
  have hI' : -I * (y : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hy'
  have hlog : log (-I * (y : ℂ)) = log (I * (y : ℂ)) - (Real.sign y : ℂ) * (Real.pi * I) := by
    rcases lt_or_gt_of_ne hy with h | h
    · have e1 : -I * (y : ℂ) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
      have e2 : I * (y : ℂ) = ((-y : ℝ) : ℂ) * -I := by push_cast; ring
      rw [e1, e2, log_ofReal_mul (by linarith) I_ne_zero,
        log_ofReal_mul (by linarith) (neg_ne_zero.2 I_ne_zero), log_I, log_neg_I,
        Real.sign_of_neg h]
      push_cast
      ring
    · have e1 : -I * (y : ℂ) = (y : ℂ) * -I := by ring
      have e2 : I * (y : ℂ) = (y : ℂ) * I := mul_comm _ _
      rw [e1, e2, log_ofReal_mul h I_ne_zero, log_ofReal_mul h (neg_ne_zero.2 I_ne_zero), log_I,
        log_neg_I, Real.sign_of_pos h]
      push_cast
      ring
  rw [weight, pow_one, cpow_def_of_ne_zero hI, cpow_def_of_ne_zero hI', hlog,
    show log (I * (y : ℂ)) * (-(3 / 2) : ℂ) =
      log (I * (y : ℂ)) * (-(1 / 2) : ℂ) - log (I * (y : ℂ)) by ring,
    Complex.exp_sub, exp_log hI,
    show (log (I * (y : ℂ)) - (Real.sign y : ℂ) * (Real.pi * I)) * (-(1 / 2) : ℂ) =
      log (I * (y : ℂ)) * (-(1 / 2) : ℂ) + (Real.sign y : ℂ) * (Real.pi / 2 * I) by ring,
    Complex.exp_add]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [Real.sign_of_neg h]
    push_cast
    rw [neg_one_mul, ← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    field_simp
    linear_combination I_sq
  · rw [Real.sign_of_pos h]
    push_cast
    rw [one_mul, exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    field_simp
    linear_combination I_sq

/-- The Kontsevich function is `-1/2` times the radial values of the series of the character. -/
theorem radialValue_etaSign (x : ℚ) :
    radialValue 1 etaSign x = -2 * kontsevichPhi x := by
  have hser : ∀ τ : ℂ, series 1 etaSign τ = -2 * etaEichler τ := by
    intro τ
    rw [etaEichler, ← mul_assoc, show (-2 : ℂ) * -(1 / 2) = 1 by norm_num, one_mul]
    refine tsum_congr fun n => ?_
    rw [pow_one, etaSign_natCast]
    congr 2
    push_cast
    ring
  have hδ : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have h := (tendsto_etaEichler x (C := 1) one_pos hδ
    (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      simp [abs_of_pos ht, ht])).const_mul (-2 : ℂ)
  rw [radialValue]
  exact (h.congr fun t => (hser _).symm).limUnder_eq

/-- **Quantum modularity.**  `φ(x) + (ix)^(-3/2) φ(-1/x)` extends to a real-analytic function on
`ℝ ∖ {0}`. -/
theorem exists_analytic_kontsevichPhi_add :
    ∃ h : ℝ → ℂ, (∀ y : ℝ, y ≠ 0 → AnalyticAt ℝ h y) ∧
      ∀ x : ℚ, x ≠ 0 →
        kontsevichPhi x + (I * (x : ℂ)) ^ (-(3 / 2) : ℂ) * kontsevichPhi (-1 / x) = h x := by
  have hex : ∀ y₀ : ℝ, ∃ g : ℝ → ℂ, y₀ ≠ 0 → AnalyticAt ℝ g y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ x : ℚ,
      (x : ℝ) = y →
        kontsevichPhi x + (I * (x : ℂ)) ^ (-(3 / 2) : ℂ) * kontsevichPhi (-1 / x) = g y := by
    intro y₀
    by_cases hy₀ : y₀ = 0
    · exact ⟨0, fun h => absurd hy₀ h⟩
    obtain ⟨g, hg, hev⟩ := exists_analyticAt_radialValue_inversion (le_refl 1) (by decide : Even 12)
      (u := 5) (by norm_num) etaSign_mem_space hy₀
    refine ⟨fun y => -(1 / 2 : ℂ) * g y, fun _ => ⟨analyticAt_const.mul hg, ?_⟩⟩
    filter_upwards [hev, eventually_ne_nhds hy₀] with y hy hy0 x hxy
    subst hxy
    rw [← ofReal_ratCast, I_mul_cpow_eq hy0, ← hy x rfl, finFourier_etaSign, radialValue_etaSign,
      radialValue_etaSign]
    ring
  choose g hg using hex
  have hrat : ∀ y : ℝ, ∃ᶠ z in 𝓝 y, ∃ x : ℚ, (x : ℝ) = z := fun y =>
    mem_closure_iff_frequently.1 (Rat.denseRange_cast (𝕜 := ℝ) y)
  refine ⟨fun y => g y y, fun y₀ hy₀ => ?_, fun x hx => ?_⟩
  · refine (hg y₀ hy₀).1.congr ?_
    filter_upwards [(hg y₀ hy₀).2.eventually_nhds, (hg y₀ hy₀).1.eventually_analyticAt,
      eventually_ne_nhds hy₀] with y hy hga hy0
    have hfr : ∃ᶠ z in 𝓝 y, g y₀ z - g y z ∈ ({0} : Set ℂ) := by
      refine ((hrat y).and_eventually (hy.and (hg y hy0).2)).mono ?_
      rintro z ⟨⟨x, hxz⟩, h1, h2⟩
      rw [mem_singleton_iff, sub_eq_zero, ← h1 x hxz, h2 x hxz]
    have h0 := isClosed_singleton.mem_of_frequently_of_tendsto hfr
      (hga.continuousAt.tendsto.sub (hg y hy0).1.continuousAt.tendsto)
    rwa [mem_singleton_iff, sub_eq_zero] at h0
  · have hx' : (x : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hx
    exact (hg x hx').2.self_of_nhds x rfl

end EichlerIntegral
