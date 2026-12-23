/-
Even weights of stretched exponential decay with band-limited Fourier transform.
-/
import Canon.Lemmas.Analysis.FilterFunction
import Canon.Lemmas.LatticeDynamics.StretchedExp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Band-limited weights with stretched exponential decay

For every `γ > 0` and `η > 0` there is an even weight of integral one whose Fourier integral
vanishes at the frequencies of modulus at least `γ` and which decays like
`exp (-η r / log (e + r) ^ 2)`: a band-limited kernel times the product of `sinc (a n t) ^ 2` for a
summable sequence `a` that falls as slowly as `1 / (n log n ^ 2)` and starts late.

* `integral_mul_sinc_mul_exp_eq_zero`: a factor `sinc (a t)` widens the band by `a`.
* `exists_summableSteps`: the sequence of steps.
* `FurtherTheorems.SpectralFlow.exists_weight_rate`: the weight, for every rate of the decay.
-/

open MeasureTheory Filter Set Real
open scoped Topology

/-- The `sinc` function is an average of characters. -/
theorem sinc_eq_intervalIntegral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ((sinc (a * t) : ℝ) : ℂ) =
      (2 * a : ℂ)⁻¹ * ∫ s in (-a)..a, Complex.exp (Complex.I * t * s) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [mul_zero, sinc_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    field_simp
    ring
  · have hc : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
    have hat : a * t ≠ 0 := mul_ne_zero ha.ne' ht
    rw [integral_exp_mul_complex hc, sinc_of_ne_zero hat, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.sin]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    push_cast
    field_simp
    rw [show -((a : ℂ) * t * Complex.I) = Complex.I * t * -(a : ℂ) by ring,
      show (a : ℂ) * t * Complex.I = Complex.I * t * a by ring]
    linear_combination (Complex.exp (Complex.I * t * -(a : ℂ)) -
      Complex.exp (Complex.I * t * a)) * Complex.I_sq

/-- A Fourier integral that vanishes outside a band still vanishes outside the band widened by
`a` after multiplication by `sinc (a t)`. -/
theorem integral_mul_sinc_mul_exp_eq_zero {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ c, b < |c| → ∫ t, (f t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0)
    {c : ℝ} (hc : b + a < |c|) :
    ∫ t, ((f t * sinc (a * t) : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0 := by
  set μ := volume.restrict (uIoc (-a) a)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry fun (s t : ℝ) =>
      (f t : ℂ) * Complex.exp (((c + s) * t : ℝ) * Complex.I)) (μ.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hf.norm).mono' ?_ (.of_forall fun p => ?_)
    · exact hf.ofReal.aestronglyMeasurable.comp_snd.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · simp [Function.uncurry, Complex.norm_exp]
  have hswap := intervalIntegral_integral_swap (a := -a) (b := a) (μ := volume)
    (f := fun (s t : ℝ) =>
      (f t : ℂ) * Complex.exp (((c + s) * t : ℝ) * Complex.I)) hint
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun s hs => ?_] at hswap
  swap
  · refine hb (c + s) ?_
    rw [uIcc_of_le (by linarith)] at hs
    have h1 : |s| ≤ a := abs_le.2 hs
    have h2 := abs_add_le (c + s) (-s)
    rw [add_neg_cancel_right, abs_neg] at h2
    linarith
  rw [intervalIntegral.integral_zero] at hswap
  calc ∫ t, ((f t * sinc (a * t) : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I)
      = ∫ t, (2 * a : ℂ)⁻¹ *
          ∫ s in (-a)..a, (f t : ℂ) * Complex.exp (((c + s) * t : ℝ) * Complex.I) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        rw [Complex.ofReal_mul, sinc_eq_intervalIntegral ha, mul_left_comm (f t : ℂ),
          mul_assoc (2 * (a : ℂ))⁻¹, mul_right_comm, ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = 0 := by rw [integral_const_mul, ← hswap, mul_zero]

/-- A slowly falling sequence of steps with partial sums at most `b`, whose multiples by a large
`r` stay above `e` for about `η r / log (e + r) ^ 2` terms. -/
theorem exists_summableSteps {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ (s : ℕ → ℝ) (M : ℕ), (∀ n, 0 < s n) ∧ (∀ N, ∑ n ∈ Finset.range N, s n ≤ b) ∧
      ∀ r, 0 ≤ r → ∀ n : ℕ, (n + M + 1 : ℝ) ≤ η * LatticeDynamics.logDampedExponent r →
        exp 1 ≤ s n * r := by
  set L : ℕ → ℝ := fun n => log (exp 1 + n)
  have hL : ∀ n, 1 ≤ L n := fun n =>
    LatticeDynamics.one_le_log_exp_one_add (Nat.cast_nonneg n)
  set c := 4 * exp 1 * η with hc
  have hc0 : 0 < c := by positivity
  set M := ⌈exp (10 * c / b) + η * (1 + η)⌉₊
  have hM : exp (10 * c / b) + η * (1 + η) ≤ M := Nat.le_ceil _
  refine ⟨fun n => c / ((n + M + 1) * L (n + M) ^ 2), M, fun n => by
    have := hL (n + M)
    positivity, fun N => ?_, fun r hr n hn => ?_⟩
  · have hstep : ∀ n : ℕ, c / ((n + M + 1) * L (n + M) ^ 2) ≤
        10 * c * ((L (n + M))⁻¹ - (L (n + 1 + M))⁻¹) := by
      intro n
      rw [show n + 1 + M = n + M + 1 by ring, show (n + M + 1 : ℝ) = ((n + M : ℕ) : ℝ) + 1 by
        push_cast; ring]
      generalize n + M = n
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have h0 : 0 < exp 1 + (n : ℝ) := by positivity
      have h1 : L (n + 1) ≤ L n + 1 := by
        have h : exp 1 + ((n + 1 : ℕ) : ℝ) ≤ (exp 1 + n) * exp 1 := by
          push_cast
          nlinarith [add_one_le_exp (1 : ℝ), mul_nonneg hn (exp_pos 1).le]
        simpa [L, log_mul h0.ne' (exp_pos 1).ne'] using log_le_log (by positivity) h
      have h2 : 1 / (5 * (n + 1 : ℝ)) ≤ L (n + 1) - L n := by
        have h := one_sub_inv_le_log_of_pos
          (show 0 < (exp 1 + ((n + 1 : ℕ) : ℝ)) / (exp 1 + n) by positivity)
        rw [inv_div, log_div (by positivity) h0.ne'] at h
        refine le_trans ?_ h
        push_cast
        rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_one_lt_d9]
      have hL1 : 0 < L n := zero_lt_one.trans_le (hL n)
      have hL2 : 0 < L (n + 1) := zero_lt_one.trans_le (hL (n + 1))
      rw [inv_sub_inv hL1.ne' hL2.ne', ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : L (n + 1) ≤ 2 * L n := by linarith [hL n]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc0.le hL1.le)
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * c * L n ^ 2 by positivity)]
    refine (Finset.sum_le_sum fun n _ => hstep n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n => (L (n + M))⁻¹), zero_add]
    have h1 : 10 * c / b ≤ L M := (le_log_iff_exp_le (by positivity)).2
      (by nlinarith [exp_pos (1 : ℝ)])
    have h2 : (0 : ℝ) ≤ (L (N + M))⁻¹ := inv_nonneg.2 (zero_le_one.trans (hL _))
    have h3 : 10 * c * (L M)⁻¹ ≤ b := by
      rw [← div_eq_mul_inv, div_le_iff₀ (zero_lt_one.trans_le (hL M)), mul_comm b]
      exact (div_le_iff₀ hb).1 h1
    nlinarith
  · set l := log (exp 1 + r) with hl
    have hl1 : 1 ≤ l := LatticeDynamics.one_le_log_exp_one_add hr
    have hnr : (n + M + 1 : ℝ) ≤ η * r := hn.trans
      (mul_le_mul_of_nonneg_left (LatticeDynamics.logDampedExponent_le_self hr) hη.le)
    have hr1 : 1 + η ≤ r := by
      have : η * (1 + η) ≤ η * r := by
        linarith [exp_pos (10 * c / b), (n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact le_of_mul_le_mul_left this hη
    have hLl : L (n + M) ≤ 2 * l := by
      rw [hl, ← log_rpow (by positivity), rpow_two]
      refine log_le_log (by positivity) ?_
      push_cast
      nlinarith [exp_pos (1 : ℝ), add_one_le_exp (1 : ℝ)]
    have hLn := hL (n + M)
    rw [LatticeDynamics.logDampedExponent, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hn
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc exp 1 * ((n + M + 1) * L (n + M) ^ 2) ≤ exp 1 * ((n + M + 1) * (2 * l) ^ 2) := by gcongr
      _ = 4 * exp 1 * ((n + M + 1) * l ^ 2) := by ring
      _ ≤ 4 * exp 1 * (η * r) := by gcongr
      _ = _ := by rw [hc]; ring

/-- For `γ > 0` there is an even weight of integral one with Fourier integral zero at the
frequencies of modulus at least `γ` and stretched exponential decay of any given rate `η`. -/
theorem FurtherTheorems.SpectralFlow.exists_weight_rate {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ w : ℝ → ℝ, (∀ t, w (-t) = w t) ∧ Integrable w ∧ ∫ t, w t = 1 ∧
      (∀ c : ℝ, γ ≤ |c| → ∫ t, (w t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0) ∧
      ∃ K > 0, ∀ t, |w t| ≤ K * exp (-(η * LatticeDynamics.logDampedExponent |t|)) := by
  obtain ⟨g, hcont, heven, ⟨G, hG⟩, hmom, hone, hfourier⟩ :=
    exists_even_kernel_fourier_eq_zero (show 0 < γ / 4 by positivity)
  have hg : Integrable g := (hmom 0).mono' hcont.aestronglyMeasurable (.of_forall fun u => by simp)
  set M := ∫ u, |u| ^ 1 * |g u|
  have hM : 0 ≤ M := integral_nonneg fun u => by positivity
  set b := min (γ / 8) (1 / (4 * (M + 1)))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  obtain ⟨s, m, hs, hsum, hlarge⟩ := exists_summableSteps hb (half_pos hη)
  set p : ℕ → ℝ → ℝ := fun N t => ∏ n ∈ Finset.range N, sinc (s n * t) ^ 2
  have hp1 : ∀ n t, sinc (s n * t) ^ 2 ≤ 1 := fun n t => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  have hp0 : ∀ N t, 0 ≤ p N t := fun N t => Finset.prod_nonneg fun n _ => sq_nonneg _
  have hpanti : ∀ t, Antitone fun N => p N t := fun t => antitone_nat_of_succ_le fun N => by
    simp only [p, Finset.prod_range_succ]
    exact mul_le_of_le_one_right (hp0 N t) (hp1 N t)
  have hple : ∀ N t, p N t ≤ 1 := fun N t =>
    Finset.prod_le_one (fun n _ => sq_nonneg _) fun n _ => hp1 n t
  have hbdd : ∀ t, BddBelow (range fun N => p N t) := fun t =>
    ⟨0, forall_mem_range.2 fun N => hp0 N t⟩
  set P : ℝ → ℝ := fun t => ⨅ N, p N t
  have hlim : ∀ t, Tendsto (fun N => p N t) atTop (𝓝 (P t)) := fun t =>
    tendsto_atTop_ciInf (hpanti t) (hbdd t)
  have hP0 : ∀ t, 0 ≤ P t := fun t => ge_of_tendsto' (hlim t) fun N => hp0 N t
  have hP1 : ∀ t, P t ≤ 1 := fun t => le_of_tendsto' (hlim t) fun N => hple N t
  have hnear : ∀ N t, 1 - p N t ≤ 2 * |t| * ∑ n ∈ Finset.range N, s n := by
    intro N t
    induction N with
    | zero => simp [p]
    | succ N ih =>
      simp only [p, Finset.prod_range_succ, Finset.sum_range_succ] at ih ⊢
      have hs1 : 1 - sinc (s N * t) ≤ |t| * s N := by
        rcases eq_or_ne (s N * t) 0 with h0 | h0
        · rw [h0, sinc_zero, sub_self]
          exact mul_nonneg (abs_nonneg _) (hs N).le
        · have h := sinc_eq_intervalIntegral (hs N) t
          have hb' : ‖∫ r in (-s N)..(s N), ((1 : ℂ) - Complex.exp (Complex.I * t * r))‖ ≤
              (|t| * s N) * |s N - -s N| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
            rw [uIoc_of_le (by linarith [hs N])] at hr
            rw [norm_sub_rev, show Complex.I * (t : ℂ) * r = Complex.I * ((t * r : ℝ) : ℂ) by
              push_cast; ring]
            refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hr.1.le, hr.2⟩) (abs_nonneg _)
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
            show ∫ r in (-s N)..(s N), Complex.exp (Complex.I * t * r) =
              (2 * s N : ℂ) * (sinc (s N * t) : ℝ) by
              rw [h, mul_inv_cancel_left₀ (by simpa using (hs N).ne')],
            Complex.real_smul, mul_one, show ((s N - -s N : ℝ) : ℂ) - (2 * s N : ℂ) *
              (sinc (s N * t) : ℝ) = ((2 * s N * (1 - sinc (s N * t)) : ℝ) : ℂ) by
              push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (show 0 ≤ 2 * s N by linarith [hs N])
              (sub_nonneg.2 (sinc_le_one (s N * t)))),
            abs_of_nonneg (show 0 ≤ s N - -s N by linarith [hs N])] at hb'
          nlinarith [hs N]
      nlinarith [mul_nonneg (sub_nonneg.2 (hple N t)) (sub_nonneg.2 (hp1 N t)),
        sq_nonneg (1 - sinc (s N * t))]
  have hPnear : ∀ t, 1 - P t ≤ 2 * b * |t| := fun t =>
    le_of_tendsto' ((hlim t).const_sub 1) fun N => (hnear N t).trans
      (by rw [mul_right_comm]; gcongr; exact hsum N)
  have hpc : ∀ N, Continuous (p N) := fun N =>
    continuous_finsetProd _ fun n _ =>
      (continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hgp : ∀ N, Integrable fun t => g t * p N t := fun N => hg.norm.mono'
    (hcont.mul (hpc N)).aestronglyMeasurable (.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (hp0 N t)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hple N t))
  have hgPm : AEStronglyMeasurable (fun t => g t * P t) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hgp N).aestronglyMeasurable)
      (.of_forall fun t => (hlim t).const_mul (g t))
  have hgP : Integrable fun t => g t * P t := hg.norm.mono' hgPm (.of_forall fun t => by
    rw [norm_mul, Real.norm_of_nonneg (hP0 t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hP1 t))
  set I := ∫ t, g t * P t
  have hI : 1 / 2 ≤ I := by
    have h1 : ∫ t, (g t - g t * P t) ≤ ∫ t, 2 * b * (|t| ^ 1 * |g t|) := by
      refine integral_mono (hg.sub hgP) ((hmom 1).const_mul _) fun t => ?_
      calc g t - g t * P t = g t * (1 - P t) := by ring
        _ ≤ |g t| * (2 * b * |t|) :=
          mul_le_mul (le_abs_self _) (hPnear t) (sub_nonneg.2 (hP1 t)) (abs_nonneg _)
        _ = _ := by ring
    rw [integral_sub hg hgP, hone, integral_const_mul] at h1
    have h2 : b * (M + 1) ≤ 1 / 4 := by
      calc b * (M + 1) ≤ 1 / (4 * (M + 1)) * (M + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = 1 / 4 := by field_simp
    linarith
  refine ⟨fun t => g t * P t / I, fun t => ?_, hgP.div_const I, ?_, fun c hc => ?_,
    2 * (|G| + 1) * exp (2 * (m + 1)), by positivity, fun t => ?_⟩
  · simp only [P, p, heven t, mul_neg, sinc_neg]
  · rw [integral_div, div_self (by linarith : I ≠ 0)]
  · have hzero : ∀ N (c : ℝ), γ / 4 + 2 * ∑ n ∈ Finset.range N, s n < |c| →
        ∫ t, ((g t * p N t : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0 := by
      intro N
      induction N with
      | zero => intro c hc; simpa [p] using hfourier c (by simpa using hc.le)
      | succ N ih =>
        intro c hc
        rw [Finset.sum_range_succ] at hc
        have h1 : Integrable fun t => g t * p N t * sinc (s N * t) := (hgp N).norm.mono'
          ((hgp N).aestronglyMeasurable.mul
            (continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (.of_forall fun t => by
            rw [norm_mul _ (sinc _)]
            exact mul_le_of_le_one_right (norm_nonneg _) (abs_sinc_le_one _))
        have h := integral_mul_sinc_mul_exp_eq_zero h1 (hs N)
          (b := γ / 4 + 2 * ∑ n ∈ Finset.range N, s n + s N)
          (fun c hc => integral_mul_sinc_mul_exp_eq_zero (hgp N) (hs N) ih hc) (c := c)
          (by linarith)
        simpa [p, Finset.prod_range_succ, pow_two, mul_assoc] using h
    have hlimI : Tendsto (fun N => ∫ t, ((g t * p N t : ℝ) : ℂ) *
        Complex.exp ((c * t : ℝ) * Complex.I)) atTop
        (𝓝 (∫ t, ((g t * P t : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I))) := by
      refine tendsto_integral_of_dominated_convergence (fun t => |g t|)
        (fun N => (hgp N).ofReal.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop))) hg.abs (fun N => .of_forall fun t => ?_)
        (.of_forall fun t => ((Complex.continuous_ofReal.tendsto _).comp
          ((hlim t).const_mul (g t))).mul_const _)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (hp0 N t)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hple N t)
    have h0 : ∫ t, ((g t * P t : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0 :=
      tendsto_nhds_unique hlimI (tendsto_const_nhds.congr fun N => (hzero N c (by
        have := hsum N
        have : b ≤ γ / 8 := min_le_left _ _
        linarith)).symm)
    simp only [Complex.ofReal_div, div_mul_eq_mul_div]
    rw [integral_div, h0, zero_div]
  · set r := |t|
    set u := LatticeDynamics.logDampedExponent r
    have hu : 0 ≤ u := LatticeDynamics.logDampedExponent_nonneg (abs_nonneg t)
    set N := ⌊η / 2 * u⌋₊ - m
    have hN1 : η / 2 * u < N + m + 1 := (Nat.lt_floor_add_one _).trans_le (by
      exact_mod_cast (by omega : ⌊η / 2 * u⌋₊ + 1 ≤ N + m + 1))
    have hprod : P t ≤ exp (2 * (m + 1)) * exp (-(η * u)) := by
      calc P t ≤ p N t := ciInf_le (hbdd t) N
        _ ≤ ∏ _n ∈ Finset.range N, exp (-2) := by
            refine Finset.prod_le_prod (fun n _ => sq_nonneg _) fun n hn => ?_
            have hnm : n + m + 1 ≤ ⌊η / 2 * u⌋₊ := by
              have := Finset.mem_range.1 hn
              omega
            have hl := hlarge r (abs_nonneg t) n
              (le_trans (by exact_mod_cast hnm) (Nat.floor_le (by positivity)))
            have hx : exp 1 ≤ |s n * t| := by rwa [abs_mul, abs_of_pos (hs n)]
            have hx0 : s n * t ≠ 0 := abs_pos.1 ((exp_pos 1).trans_le hx)
            have hsinc : |sinc (s n * t)| ≤ |s n * t|⁻¹ := by
              rw [sinc_of_ne_zero hx0, abs_div, div_eq_mul_inv]
              exact mul_le_of_le_one_left (inv_nonneg.2 (abs_nonneg _)) (abs_sin_le_one _)
            rw [← sq_abs, show exp (-2) = (exp 1)⁻¹ ^ 2 by
              rw [← exp_neg, ← exp_nat_mul]; norm_num]
            exact pow_le_pow_left₀ (abs_nonneg _) (hsinc.trans (inv_anti₀ (exp_pos 1) hx)) 2
        _ = exp (-2 * N) := by
            rw [Finset.prod_const, Finset.card_range, ← exp_nat_mul, mul_comm]
        _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
    have hI0 : 0 < I := by linarith
    rw [abs_div, abs_mul, abs_of_nonneg (hP0 t), abs_of_pos hI0, div_le_iff₀ hI0]
    calc |g t| * P t ≤ (|G| + 1) * (exp (2 * (m + 1)) * exp (-(η * u))) :=
          mul_le_mul (((hG t).trans (le_abs_self G)).trans (le_add_of_nonneg_right zero_le_one))
            hprod (hP0 t) (by positivity)
      _ = (|G| + 1) * exp (2 * (m + 1)) * exp (-(η * u)) * 1 := by ring
      _ ≤ (|G| + 1) * exp (2 * (m + 1)) * exp (-(η * u)) * (2 * I) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- For `γ > 0` there is an even weight of integral one with Fourier integral zero at the
frequencies of modulus at least `γ` and stretched exponential decay. -/
theorem exists_weight_stretchedExp {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : ℝ → ℝ, (∀ t, w (-t) = w t) ∧ Integrable w ∧ ∫ t, w t = 1 ∧
      (∀ c : ℝ, γ ≤ |c| → ∫ t, (w t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0) ∧
      ∃ K > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K * exp (-(η * LatticeDynamics.logDampedExponent |t|)) :=
  let ⟨w, h1, h2, h3, h4, K, hK, h5⟩ := FurtherTheorems.SpectralFlow.exists_weight_rate hγ one_pos
  ⟨w, h1, h2, h3, h4, K, hK, 1, one_pos, h5⟩
