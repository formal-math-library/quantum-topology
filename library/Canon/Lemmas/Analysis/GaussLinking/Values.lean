/-
Values of the Gauss linking integral: coplanar curves and the two circles of the Hopf link.
-/
import Canon.Lemmas.Analysis.GaussLinking

/-!
# Values of the Gauss linking integral

* `GaussLinking.gaussLinking_eq_zero_of_coplanar`: the Gauss linking integral of two curves lying
  in one horizontal plane vanishes.
* `GaussLinking.gaussLinking_hopf_neg`, `GaussLinking.gaussLinking_hopf_gt`: the Gauss linking
  integral of the circles `s ↦ (cos s, sin s, 0)` and `t ↦ (1 + cos t, 0, sin t)` lies strictly
  between `-8π` and `0`.
* `GaussLinking.gaussLinking_hopf_eq_of_int`: hence it is `-4π` as soon as it is an integer
  multiple of `4π`.

The two bounds are proved without computing the integral: with `x = (1 - cos s) (1 + cos t)` the
integrand is `(x - 1) / (1 + 2 x) ^ (3 / 2)`.  It is at most `(x - 1) / 3 ^ (3 / 2)`, with strict
inequality for `s = 0`, and the double integral of `x - 1` vanishes.  It is at least
`-1 + x - x ^ 2 / 4`, whose double integral is `-9π² / 4 > -8π`.
-/

open MeasureTheory Set

namespace GaussLinking

/-! ### Coplanar curves -/

/-- The velocity of a curve that stays in a horizontal plane has vanishing third coordinate. -/
theorem deriv_thd_eq_zero {c : ℝ → ℝ × ℝ × ℝ} {k : ℝ} (hc : ∀ s, (c s).2.2 = k) (s : ℝ) :
    (deriv c s).2.2 = 0 := by
  by_cases h : DifferentiableAt ℝ c s
  · have h₁ := hasDerivAt_c3 h.hasDerivAt
    have h₂ : (fun τ => (c τ).2.2) = fun _ => k := funext hc
    rw [h₂] at h₁
    exact h₁.unique (hasDerivAt_const s k)
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

/-- The Gauss linking integral of two curves lying in one horizontal plane vanishes. -/
theorem gaussLinking_eq_zero_of_coplanar {T k : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (hc₁ : ∀ s, (c₁ s).2.2 = k) (hc₂ : ∀ t, (c₂ t).2.2 = k) : gaussLinking T c₁ c₂ = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := by
    intro s t
    have e₁ := deriv_thd_eq_zero hc₁ s
    have e₂ := deriv_thd_eq_zero hc₂ t
    simp [gaussIntegrand, det3, e₁, e₂, hc₁ s, hc₂ t]
  simp [gaussLinking, h]

/-! ### The Hopf link -/

/-- The Gauss integrand of the two circles of the Hopf link, in closed form. -/
theorem gaussIntegrand_hopf (s t : ℝ) :
    gaussIntegrand (deriv (fun s : ℝ => (Real.cos s, Real.sin s, (0 : ℝ))) s)
        (deriv (fun t : ℝ => (1 + Real.cos t, (0 : ℝ), Real.sin t)) t)
        ((Real.cos s, Real.sin s, (0 : ℝ)) - (1 + Real.cos t, (0 : ℝ), Real.sin t)) =
      ((1 - Real.cos s) * (1 + Real.cos t) - 1) /
        Real.sqrt (1 + 2 * ((1 - Real.cos s) * (1 + Real.cos t))) ^ 3 := by
  have h₁ : deriv (fun s : ℝ => (Real.cos s, Real.sin s, (0 : ℝ))) s =
      (-Real.sin s, Real.cos s, 0) :=
    ((Real.hasDerivAt_cos s).prodMk
      ((Real.hasDerivAt_sin s).prodMk (hasDerivAt_const s (0 : ℝ)))).deriv
  have h₂ : deriv (fun t : ℝ => (1 + Real.cos t, (0 : ℝ), Real.sin t)) t =
      (-Real.sin t, 0, Real.cos t) :=
    (((Real.hasDerivAt_cos t).const_add 1).prodMk
      ((hasDerivAt_const t (0 : ℝ)).prodMk (Real.hasDerivAt_sin t))).deriv
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have e₁ : det3 (-Real.sin s, Real.cos s, 0) (-Real.sin t, 0, Real.cos t)
      ((Real.cos s, Real.sin s, (0 : ℝ)) - (1 + Real.cos t, (0 : ℝ), Real.sin t)) =
      (1 - Real.cos s) * (1 + Real.cos t) - 1 := by
    simp only [det3, Prod.fst_sub, Prod.snd_sub]
    linear_combination Real.cos t * hs - Real.cos s * ht
  have e₂ : dot3 ((Real.cos s, Real.sin s, (0 : ℝ)) - (1 + Real.cos t, (0 : ℝ), Real.sin t))
      ((Real.cos s, Real.sin s, (0 : ℝ)) - (1 + Real.cos t, (0 : ℝ), Real.sin t)) =
      1 + 2 * ((1 - Real.cos s) * (1 + Real.cos t)) := by
    simp only [dot3, Prod.fst_sub, Prod.snd_sub]
    linear_combination hs + ht
  rw [h₁, h₂, gaussIntegrand, e₁, e₂]

/-- For `x ≥ 0` the quantity `(x - 1) / (1 + 2 x) ^ (3 / 2)` is at most `(x - 1) / 3 ^ (3 / 2)`. -/
theorem sub_one_div_sqrt_pow_le {x : ℝ} (hx : 0 ≤ x) :
    (x - 1) / Real.sqrt (1 + 2 * x) ^ 3 ≤ (x - 1) / Real.sqrt 3 ^ 3 := by
  have hr : 0 < Real.sqrt (1 + 2 * x) := Real.sqrt_pos.mpr (by linarith)
  have hρ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ (pow_pos hr 3) (pow_pos hρ 3)]
  rcases le_total 1 x with h | h
  · have : Real.sqrt 3 ^ 3 ≤ Real.sqrt (1 + 2 * x) ^ 3 :=
      pow_le_pow_left₀ hρ.le (Real.sqrt_le_sqrt (by linarith)) 3
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · have : Real.sqrt (1 + 2 * x) ^ 3 ≤ Real.sqrt 3 ^ 3 :=
      pow_le_pow_left₀ hr.le (Real.sqrt_le_sqrt (by linarith)) 3
    exact mul_le_mul_of_nonpos_left this (by linarith)

/-- The Gauss linking integral of the two circles of the Hopf link, `s ↦ (cos s, sin s, 0)` and
`t ↦ (1 + cos t, 0, sin t)`, is negative. -/
theorem gaussLinking_hopf_neg :
    gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) < 0 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hρ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ1 : 1 < Real.sqrt 3 ^ 3 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact one_lt_pow₀ h1 (by norm_num)
  set x : ℝ → ℝ → ℝ := fun s t => (1 - Real.cos s) * (1 + Real.cos t) with hx
  have hx0 : ∀ s t, 0 ≤ x s t := fun s t =>
    mul_nonneg (sub_nonneg.2 (Real.cos_le_one s)) (by linarith [Real.neg_one_le_cos t])
  set φ : ℝ → ℝ → ℝ := fun s t => (x s t - 1) / Real.sqrt (1 + 2 * x s t) ^ 3 with hφ
  set ψ : ℝ → ℝ → ℝ := fun s t => (x s t - 1) / Real.sqrt 3 ^ 3 with hψ
  have hxc : Continuous (Function.uncurry x) := by
    simp only [hx, Function.uncurry_def]
    fun_prop
  have hφc : Continuous (Function.uncurry φ) := by
    simp only [hφ, Function.uncurry_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    exact (pow_pos (Real.sqrt_pos.mpr (by linarith [hx0 p.1 p.2])) 3).ne'
  have hψc : Continuous (Function.uncurry ψ) := by
    simp only [hψ, Function.uncurry_def]
    fun_prop
  have hle : ∀ s t, φ s t ≤ ψ s t := fun s t => sub_one_div_sqrt_pow_le (hx0 s t)
  -- the two inner integrals
  have hΦc : Continuous fun s => ∫ t in (0 : ℝ)..2 * Real.pi, φ s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφc 0 (2 * Real.pi)
  have hΨc : Continuous fun s => ∫ t in (0 : ℝ)..2 * Real.pi, ψ s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hψc 0 (2 * Real.pi)
  have hΦΨ : ∀ s, (∫ t in (0 : ℝ)..2 * Real.pi, φ s t) ≤ ∫ t in (0 : ℝ)..2 * Real.pi, ψ s t := by
    intro s
    refine intervalIntegral.integral_mono_on hπ.le ?_ ?_ fun t _ => hle s t
    · exact (hφc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
    · exact (hψc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
  have hΨ : ∀ s, (∫ t in (0 : ℝ)..2 * Real.pi, ψ s t) =
      -(2 * Real.pi * Real.cos s) / Real.sqrt 3 ^ 3 := by
    intro s
    have e : ∀ t, ψ s t = ((1 - Real.cos s) * Real.cos t - Real.cos s) / Real.sqrt 3 ^ 3 := by
      intro t
      simp only [hψ, hx]
      ring
    simp only [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      integral_cos, intervalIntegral.integral_const]
    · simp
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hΦ0 : (∫ t in (0 : ℝ)..2 * Real.pi, φ 0 t) = -(2 * Real.pi) := by
    have e : ∀ t, φ 0 t = -1 := by
      intro t
      simp [hφ, hx]
    simp only [e]
    rw [intervalIntegral.integral_const]
    simp
  -- the outer integral
  have key : gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) =
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, φ s t := by
    unfold gaussLinking
    simp only [gaussIntegrand_hopf]
    rfl
  have hzero : (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, ψ s t) = 0 := by
    simp only [hΨ]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, integral_cos]
    simp
  have hlt : (∫ t in (0 : ℝ)..2 * Real.pi, φ 0 t) < ∫ t in (0 : ℝ)..2 * Real.pi, ψ 0 t := by
    rw [hΦ0, hΨ]
    simp only [Real.cos_zero, mul_one]
    rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmain := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    hΦc.continuousOn hΨc.continuousOn (fun s _ => hΦΨ s) ⟨0, ⟨le_rfl, hπ.le⟩, hlt⟩
  rw [hzero] at hmain
  rw [key]
  exact hmain

/-! ### A lower bound for the Hopf link -/

/-- For `x ≥ 0` the quantity `(x - 1) / (1 + 2 x) ^ (3 / 2)` is at least `-1 + x - x ^ 2 / 4`. -/
theorem le_sub_one_div_sqrt_pow {x : ℝ} (hx : 0 ≤ x) :
    -1 + x - x ^ 2 / 4 ≤ (x - 1) / Real.sqrt (1 + 2 * x) ^ 3 := by
  have hr : 1 ≤ Real.sqrt (1 + 2 * x) := Real.one_le_sqrt.2 (by linarith)
  have hr3 : 1 ≤ Real.sqrt (1 + 2 * x) ^ 3 := one_le_pow₀ hr
  rcases le_total 1 x with h | h
  · have h0 : 0 ≤ (x - 1) / Real.sqrt (1 + 2 * x) ^ 3 := div_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg (1 - x / 2)]
  · have h1 : x - 1 ≤ (x - 1) / Real.sqrt (1 + 2 * x) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [sq_nonneg x]

/-- `∫ (1 + cos t) dt = 2π` over a period. -/
theorem integral_one_add_cos :
    ∫ t in (0 : ℝ)..2 * Real.pi, (1 + Real.cos t) = 2 * Real.pi := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos, intervalIntegral.integral_const]
  simp

/-- `∫ (1 + cos t)² dt = 3π` over a period. -/
theorem integral_one_add_cos_sq :
    ∫ t in (0 : ℝ)..2 * Real.pi, (1 + Real.cos t) ^ 2 = 3 * Real.pi := by
  have e : ∀ t : ℝ, (1 + Real.cos t) ^ 2 = 1 + 2 * Real.cos t + Real.cos t ^ 2 := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_cos, intervalIntegral.integral_const, integral_cos_sq]
  simp
  ring

/-- `∫ (1 - cos s) ds = 2π` over a period. -/
theorem integral_one_sub_cos :
    ∫ s in (0 : ℝ)..2 * Real.pi, (1 - Real.cos s) = 2 * Real.pi := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos, intervalIntegral.integral_const]
  simp

/-- `∫ (1 - cos s)² ds = 3π` over a period. -/
theorem integral_one_sub_cos_sq :
    ∫ s in (0 : ℝ)..2 * Real.pi, (1 - Real.cos s) ^ 2 = 3 * Real.pi := by
  have e : ∀ t : ℝ, (1 - Real.cos t) ^ 2 = 1 - 2 * Real.cos t + Real.cos t ^ 2 := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_cos, intervalIntegral.integral_const, integral_cos_sq]
  simp
  ring

/-- The Gauss linking integral of the two circles of the Hopf link, `s ↦ (cos s, sin s, 0)` and
`t ↦ (1 + cos t, 0, sin t)`, is larger than `-8π`. -/
theorem gaussLinking_hopf_gt :
    -(8 * Real.pi) < gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ → ℝ → ℝ := fun s t => (1 - Real.cos s) * (1 + Real.cos t) with hx
  have hx0 : ∀ s t, 0 ≤ x s t := fun s t =>
    mul_nonneg (sub_nonneg.2 (Real.cos_le_one s)) (by linarith [Real.neg_one_le_cos t])
  set φ : ℝ → ℝ → ℝ := fun s t => (x s t - 1) / Real.sqrt (1 + 2 * x s t) ^ 3 with hφ
  set χ : ℝ → ℝ → ℝ := fun s t => -1 + x s t - x s t ^ 2 / 4 with hχ
  have hφc : Continuous (Function.uncurry φ) := by
    simp only [hφ, hx, Function.uncurry_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    exact (pow_pos (Real.sqrt_pos.mpr (by linarith [hx0 p.1 p.2])) 3).ne'
  have hχc : Continuous (Function.uncurry χ) := by
    simp only [hχ, hx, Function.uncurry_def]
    fun_prop
  have hle : ∀ s t, χ s t ≤ φ s t := fun s t => le_sub_one_div_sqrt_pow (hx0 s t)
  have hΦc : Continuous fun s => ∫ t in (0 : ℝ)..2 * Real.pi, φ s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφc 0 (2 * Real.pi)
  have hΧc : Continuous fun s => ∫ t in (0 : ℝ)..2 * Real.pi, χ s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hχc 0 (2 * Real.pi)
  have hΧΦ : ∀ s, (∫ t in (0 : ℝ)..2 * Real.pi, χ s t) ≤ ∫ t in (0 : ℝ)..2 * Real.pi, φ s t := by
    intro s
    refine intervalIntegral.integral_mono_on hπ.le ?_ ?_ fun t _ => hle s t
    · exact (hχc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
    · exact (hφc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _
  have hΧ : ∀ s, (∫ t in (0 : ℝ)..2 * Real.pi, χ s t) =
      -(2 * Real.pi) + (1 - Real.cos s) * (2 * Real.pi)
        - (1 - Real.cos s) ^ 2 / 4 * (3 * Real.pi) := by
    intro s
    have e : ∀ t, χ s t = -1 + (1 - Real.cos s) * (1 + Real.cos t)
        - (1 - Real.cos s) ^ 2 / 4 * (1 + Real.cos t) ^ 2 := by
      intro t
      simp only [hχ, hx]
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_add_cos, integral_one_add_cos_sq, intervalIntegral.integral_const]
    simp
  have key : gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) =
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, φ s t := by
    unfold gaussLinking
    simp only [gaussIntegrand_hopf]
    rfl
  have hval : (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, χ s t) =
      -(9 * Real.pi ^ 2 / 4) := by
    simp only [hΧ]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div, integral_one_sub_cos, integral_one_sub_cos_sq,
      intervalIntegral.integral_const]
    simp
    ring
  have hmain : (∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, χ s t) ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, φ s t :=
    intervalIntegral.integral_mono_on hπ.le (hΧc.intervalIntegrable _ _)
      (hΦc.intervalIntegrable _ _) fun s _ => hΧΦ s
  rw [key]
  refine lt_of_lt_of_le ?_ hmain
  rw [hval]
  have h3 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- A multiple of `4π` by an integer that lies strictly between `-8π` and `0` is `-4π`. -/
theorem eq_neg_four_pi_of_int {I : ℝ} (h : ∃ k : ℤ, I = 4 * Real.pi * k) (h₁ : -(8 * Real.pi) < I)
    (h₂ : I < 0) : I = -(4 * Real.pi) := by
  obtain ⟨k, rfl⟩ := h
  have hπ := Real.pi_pos
  have hk₁ : (-2 : ℝ) < k := by nlinarith
  have hk₂ : (k : ℝ) < 0 := by nlinarith
  have hk₁' : (-2 : ℤ) < k := by exact_mod_cast hk₁
  have hk₂' : k < 0 := by exact_mod_cast hk₂
  have hk : k = -1 := by omega
  subst hk
  push_cast
  ring

/-- If the Gauss linking integral of the two circles of the Hopf link is an integer multiple of
`4π`, then it is `-4π`. -/
theorem gaussLinking_hopf_eq_of_int
    (h : ∃ k : ℤ, gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) = 4 * Real.pi * k) :
    gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) = -(4 * Real.pi) :=
  eq_neg_four_pi_of_int h gaussLinking_hopf_gt gaussLinking_hopf_neg

end GaussLinking
