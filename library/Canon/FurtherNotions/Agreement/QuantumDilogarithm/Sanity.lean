/-
Tests of Faddeev's quantum dilogarithm as a quotient of infinite products.
-/
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevEquations
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightDatum
import Canon.FurtherNotions.Agreement.QuantumDilogarithm

/-!
# Tests of Faddeev's quantum dilogarithm

The function is `Complex.faddeevPhiC`, its only extension to further parameters, and for real `b`
its limit is `Complex.faddeevPhi`.  It has the integral, the poles, the zeros, the values, the
asymptotics and the functional equations of the source.
-/

namespace FurtherNotions.QuantumDilogarithmSanity

open Complex Filter Topology

open scoped Real

variable {b : dilogParameters} {x : ℂ}

/-- In polar coordinates the parameters with `Re b > 0` are the points of the first quadrant. -/
theorem mul_exp_mem {r θ : ℝ} (hr : 0 < r) (h0 : 0 < θ) (h1 : θ < π / 2) :
    r * exp (θ * I) ∈ dilogParameters := by
  change 0 < ((r * exp (θ * I)) ^ 2).im
  rw [mul_pow, ← exp_nat_mul, ← ofReal_pow, im_ofReal_mul, Nat.cast_ofNat, ← mul_assoc,
    ← ofReal_ofNat, ← ofReal_mul, exp_ofReal_mul_I_im]
  exact mul_pos (pow_pos hr 2) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- The positive real numbers are no such parameters, but limits of them. -/
theorem ofReal_mem_closure {b : ℝ} (hb : 0 < b) :
    (b : ℂ) ∉ dilogParameters ∧ (b : ℂ) ∈ closure dilogParameters := by
  refine ⟨fun h => ?_, mem_closure_of_tendsto (b := 𝓝[>] 0)
    (f := fun ε : ℝ => (b : ℂ) + ε * I) ?_ ?_⟩
  · simp [dilogParameters, ← ofReal_pow] at h
  · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have : 0 < b * ε := mul_pos hb hε
    simpa [dilogParameters, sq, mul_comm ε] using this

theorem norm_nome_lt_one (b : dilogParameters) :
    ‖exp (2 * π * I * b ^ 2)‖ < 1 ∧ ‖exp (-(2 * π * I) / b ^ 2)‖ < 1 := by
  have hb : 0 < (b.1 ^ 2).im := b.2
  have h0 : b.1 ^ 2 ≠ 0 := fun h => hb.ne' (by rw [h, zero_im])
  refine ⟨?_, ?_⟩ <;> rw [norm_exp, Real.exp_lt_one_iff]
  · rw [show 2 * π * I * b.1 ^ 2 = ((2 * π : ℝ) : ℂ) * (I * b.1 ^ 2) by push_cast; ring,
      re_ofReal_mul, I_mul_re]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hb)
  · rw [show -(2 * π * I) / b.1 ^ 2 = ((2 * π : ℝ) : ℂ) * -(I * (b.1 ^ 2)⁻¹) by push_cast; ring,
      re_ofReal_mul, neg_re, I_mul_re, neg_neg, inv_im]
    exact mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (neg_neg_of_pos hb) (normSq_pos.2 h0))

/-- Where the denominator is not `0` the value is the quotient of the two products. -/
theorem eq_div (hx : infinitePochhammer (exp (2 * π * (b : ℂ)⁻¹ * (x - dilogPole b)))
      (exp (-(2 * π * I) / b ^ 2)) ≠ 0) :
    quantumDilogarithm b x =
      infinitePochhammer (exp (2 * π * b * (x + dilogPole b))) (exp (2 * π * I * b ^ 2)) /
        infinitePochhammer (exp (2 * π * (b : ℂ)⁻¹ * (x - dilogPole b)))
          (exp (-(2 * π * I) / b ^ 2)) :=
  toMeromorphicNFOn_div_apply
    (differentiable_tprod_one_sub (norm_nome_lt_one b).1
      (f := fun x => exp (2 * π * b * (x + dilogPole b))) (by fun_prop))
    (differentiable_tprod_one_sub (norm_nome_lt_one b).2
      (f := fun x => exp (2 * π * (b : ℂ)⁻¹ * (x - dilogPole b))) (by fun_prop)) hx

/-! ### Agreement with the function given by an integral -/

/-- **Agreement for `Im b² > 0`.** -/
theorem eq_faddeevPhiC (hb : 0 < b.1.re) : quantumDilogarithm b = faddeevPhiC b :=
  quantumDilogarithm_eq_faddeevPhiC hb

/-- **Agreement for real parameters.**  Away from the poles the quantum dilogarithm tends to
`Complex.faddeevPhi b` when its parameter tends to a real number `b > 0`. -/
theorem tendsto_faddeevPhi {b : ℝ} (hb : 0 < b)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) :
    Tendsto (fun a => quantumDilogarithm a x) (comap Subtype.val (𝓝 (b : ℂ)))
      (𝓝 (faddeevPhi b x)) :=
  tendsto_quantumDilogarithm hb hx

/-- **The extension to all parameters.**  At an argument on the real line or below it, there is one
holomorphic function of `b` that is the quantum dilogarithm for `Im b² > 0`, the function
`Complex.faddeevPhiC`. -/
theorem existsUnique_extension (hx : x.im ≤ 0) {f : ℂ → ℂ} :
    (DifferentiableOn ℂ f {b | 0 < b.re} ∧
      ∀ b : dilogParameters, 0 < b.1.re → f b = quantumDilogarithm b x) ↔
        Set.EqOn f (fun b => faddeevPhiC b x) {b | 0 < b.re} := by
  refine ⟨fun h b hb => eq_faddeevPhiC_of_extension hx h.1 h.2 hb, fun h => ⟨?_, fun b hb =>
    (h hb).trans (congrFun (eq_faddeevPhiC hb) x).symm⟩⟩
  refine DifferentiableOn.congr (fun b hb => ?_) h
  exact (DifferentiableAt.comp b (f := fun b : ℂ => (b, x)) (differentiableAt_faddeevPhiC hb
    (ne_dilogPole hb (hx.trans_lt (dilogPole_im_pos hb)))) (by fun_prop)).differentiableWithinAt

/-! ### Properties -/

/-- In the strip `|Im x| < Im c_b` it is the exponential of the source's integral over `ℝ + i ε`. -/
theorem eq_exp_integral (hb : 0 < b.1.re) (hx : |x.im| < (dilogPole b).im) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < π * b.1.re) (h2 : ε < π * b.1⁻¹.re) :
    quantumDilogarithm b x = exp (∫ t : ℝ, exp (-2 * I * x * (t + ε * I)) /
      (4 * sinh (b * (t + ε * I)) * sinh ((t + ε * I) / b) * (t + ε * I))) := by
  have hx' : |x.im| < AndersenKashaev.width b / 2 := by rwa [dilogPole_im] at hx
  obtain ⟨hc, hh⟩ := AndersenKashaev.isHeight_default hb
  rw [eq_faddeevPhiC hb, AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog hb hx']
  exact congrArg exp (AndersenKashaev.integral_kernel_height_eq hb hh hc
    ⟨h0.ne', by rwa [abs_of_pos h0], by rwa [abs_of_pos h0]⟩ h0 hx')

/-- The zeros are the points `- c_b - i m b - i n b⁻¹`. -/
theorem eq_zero_iff (hb : 0 < b.1.re)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) :
    quantumDilogarithm b x = 0 ↔
      ∃ m n : ℕ, x = -dilogPole b - m * (I * b) - n * (I * (b : ℂ)⁻¹) := by
  rw [eq_faddeevPhiC hb, faddeevPhiC_eq_zero_iff hb, or_iff_right fun ⟨m, n, e⟩ => hx m n e]
  refine exists₂_congr fun m n => ?_
  rw [neg_eq_iff_eq_neg, dilogPole]
  ring_nf

/-- The function is holomorphic away from the points `c_b + i m b + i n b⁻¹`. -/
theorem differentiableAt (hb : 0 < b.1.re)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) :
    DifferentiableAt ℂ (quantumDilogarithm b) x := by
  rw [eq_faddeevPhiC hb]
  exact differentiableAt_faddeevPhiC_right hb hx

/-- These points are poles. -/
theorem tendsto_norm_atTop (hb : 0 < b.1.re) (m n : ℕ) :
    Tendsto (fun x => ‖quantumDilogarithm b x‖)
      (𝓝[≠] (dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹))) atTop := by
  rw [eq_faddeevPhiC hb]
  exact tendsto_norm_faddeevPhiC hb m n

/-- The value at the origin. -/
theorem apply_zero (hb : 0 < b.1.re) :
    quantumDilogarithm b 0 = exp (π * I * (b ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24) := by
  rw [eq_faddeevPhiC hb, faddeevPhiC_zero hb]

/-- The functional equation for `x ↦ -x`, away from the zeros and the poles. -/
theorem mul_neg (hb : 0 < b.1.re) (hx : quantumDilogarithm b x ≠ 0) :
    quantumDilogarithm b x * quantumDilogarithm b (-x) =
      exp (π * I * x ^ 2) * quantumDilogarithm b 0 ^ 2 := by
  rw [eq_faddeevPhiC hb] at hx ⊢
  exact faddeevPhiC_mul_neg hb hx

/-- The functional equations for the translations by `i b` and by `i b⁻¹`: with `y + c_b` for `x`
they are those of the source. -/
theorem apply_add (hb : 0 < b.1.re)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) :
    ((∀ m n : ℕ, x + I * b ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) →
      (1 - exp (2 * π * I * b ^ 2) * exp (2 * π * b * (x - dilogPole b))) *
        quantumDilogarithm b (x + I * b) = quantumDilogarithm b x) ∧
    ((∀ m n : ℕ, x + I * (b : ℂ)⁻¹ ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) →
      (1 - exp (2 * π * I / b ^ 2) * exp (2 * π * (b : ℂ)⁻¹ * (x - dilogPole b))) *
        quantumDilogarithm b (x + I * (b : ℂ)⁻¹) = quantumDilogarithm b x) := by
  have hp : dilogPole (b : ℂ)⁻¹ = dilogPole b := by
    rw [dilogPole, dilogPole, inv_inv, add_comm]
  have hne {y : ℂ} (hy : ∀ m n : ℕ, y ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹))
      (m n : ℕ) : y ≠ dilogPole (b : ℂ)⁻¹ + m * (I * (b : ℂ)⁻¹) + n * (I * (b : ℂ)⁻¹⁻¹) := by
    rw [hp, inv_inv, add_right_comm]
    exact hy n m
  rw [eq_faddeevPhiC hb]
  refine ⟨faddeevPhiC_add hb hx, fun hx' => ?_⟩
  have h := faddeevPhiC_add (AndersenKashaev.inv_re_pos hb) (hne hx) (hne hx')
  rw [AndersenKashaev.faddeevPhiC_inv_of_re_pos hb, AndersenKashaev.faddeevPhiC_inv_of_re_pos hb,
    hp, inv_pow, ← div_eq_mul_inv] at h
  exact h

/-- At the left end of the real line the function tends to `1`. -/
theorem tendsto_atBot (hb : 0 < b.1.re) :
    Tendsto (fun t : ℝ => quantumDilogarithm b t) atBot (𝓝 1) := by
  rw [eq_faddeevPhiC hb]
  simpa using StatementNotions.StateIntegral.tendsto_faddeevPhiC_atBot hb (e := 0)
    (by simpa using half_pos (AndersenKashaev.width_pos hb))

/-- At the right end of the real line it is asymptotic to `Φ_b(0)² exp (π i x²)`. -/
theorem tendsto_atTop (hb : 0 < b.1.re) :
    Tendsto (fun t : ℝ => quantumDilogarithm b t /
      (quantumDilogarithm b 0 ^ 2 * exp (π * I * t ^ 2))) atTop (𝓝 1) := by
  have h1 := ((tendsto_atBot hb).comp tendsto_neg_atTop_atBot).inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr fun t => ?_
  have hne (s : ℝ) : quantumDilogarithm b s ≠ 0 := fun h => by
    have hs (r : ℝ) := ne_dilogPole hb (x := r) (by simpa using dilogPole_im_pos hb)
    rw [eq_faddeevPhiC hb] at h
    rcases (faddeevPhiC_eq_zero_iff hb).1 h with ⟨m, n, e⟩ | ⟨m, n, e⟩
    · exact hs s m n e
    · exact hs (-s) m n ((ofReal_neg s).trans e)
  have h2 := mul_neg hb (hne t)
  rw [mul_comm (_ ^ 2), ← h2, Function.comp_apply, ofReal_neg, div_mul_cancel_left₀ (hne t)]

end FurtherNotions.QuantumDilogarithmSanity
