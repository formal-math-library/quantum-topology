/-
Holomorphic functions on a half strip whose edges go to two crossing curves in the plane.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Half strips near a crossing in the plane

Let `f` be a bounded holomorphic function on a half strip, and let the squares of its values on the
two edges lie on different sides of a line through `0`.  Integration of `f ^ 2` round rectangles
shows that the integrals of `|f| ^ 2` along the edges are finite.  If `f` is uniformly continuous
along the edges, it tends to `0` there, and by the maximum principle on the whole half strip.

## Main result

* `FloerAnalysis.exists_forall_norm_le_of_crossing`
-/

open Complex Filter MeasureTheory Metric Set Topology

noncomputable section

namespace FloerAnalysis

variable {ρ T : ℝ} {f : ℂ → ℂ}

/-- A uniformly continuous function with a finite integral of its square tends to zero. -/
theorem exists_forall_norm_le_of_integral_le {u : ℝ → ℂ} {C : ℝ}
    (hu : UniformContinuousOn u (Ici T)) (hC : ∀ t ≥ T, ∫ x in T..t, ‖u x‖ ^ 2 ≤ C) {ε : ℝ}
    (hε : 0 < ε) : ∃ R ≥ T, ∀ t ≥ R, ‖u t‖ ≤ ε := by
  by_contra! h
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  have hi {a b : ℝ} (ha : T ≤ a) (hb : T ≤ b) :
      IntervalIntegrable (fun x => ‖u x‖ ^ 2) volume a b :=
    ((hu.continuousOn.norm.pow 2).mono fun x hx => (le_min ha hb).trans hx.1).intervalIntegrable
  have key (n : ℕ) : ∃ t ≥ T, n * (δ / 2 * (ε / 2) ^ 2) ≤ ∫ x in T..t, ‖u x‖ ^ 2 := by
    induction n with
    | zero => exact ⟨T, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, h2⟩ := ih
      obtain ⟨t', ht', h3⟩ := h t ht
      have hT : T ≤ t' := le_trans ht ht'
      refine ⟨t' + δ / 2, by linarith, ?_⟩
      have h4 : δ / 2 * (ε / 2) ^ 2 ≤ ∫ x in t'..(t' + δ / 2), ‖u x‖ ^ 2 := by
        have h5 : ∫ _ in t'..(t' + δ / 2), (ε / 2) ^ 2 = δ / 2 * (ε / 2) ^ 2 := by
          simp
        rw [← h5]
        refine intervalIntegral.integral_mono_on (by linarith) (by simp) (hi hT (by linarith))
          fun x hx => ?_
        have h6 := h1 t' hT x (hT.trans hx.1) (by
          rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2])
        have h7 := norm_sub_norm_le (u t') (u x)
        rw [dist_eq_norm] at h6
        gcongr
        linarith
      have h5 : 0 ≤ ∫ x in t..t', ‖u x‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht' fun x _ => by positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ht) (hi ht (by linarith)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi ht hT) (hi hT (by linarith))]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (δ / 2 * (ε / 2) ^ 2))
  obtain ⟨t, ht, h2⟩ := key n
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [hC t ht]

/-- A bounded function on a long part of the strip is small in the middle if it is small on both
edges. -/
theorem norm_le_of_edges {t N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hf : ContinuousOn f (Icc 0 1 ×ℂ Icc (t - N) (t + N)))
    (hd : DifferentiableOn ℂ f (Ioo 0 1 ×ℂ Ioo (t - N) (t + N)))
    (hfρ : ∀ ζ ∈ Icc 0 1 ×ℂ Icc (t - N) (t + N), ‖f ζ‖ ≤ ρ)
    (h0 : ∀ s ∈ Icc (t - N) (t + N), ‖f (s * I)‖ ≤ ε)
    (h1 : ∀ s ∈ Icc (t - N) (t + N), ‖f (1 + s * I)‖ ≤ ε) {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1)
    (hζt : ζ.im = t) : ‖f ζ‖ ≤ ε * Real.exp (Real.log (ρ / ε) / N ^ 2) := by
  set M := Real.log (ρ / ε) with hM
  have hM0 : 0 ≤ M := Real.log_nonneg ((one_le_div hε).2 hερ)
  let q : ℂ → ℂ := fun ζ => (ζ - t * I) - (ζ - t * I) ^ 2
  have hq (ζ : ℂ) : (q ζ).re = ζ.re * (1 - ζ.re) + (ζ.im - t) ^ 2 := by
    simp [q, pow_two]
    ring
  let a : ℝ := M / N ^ 2
  have ha : 0 ≤ a := by positivity
  have hqd : Differentiable ℂ fun ζ => exp (-(a * q ζ)) := by
    simp only [q]
    fun_prop
  have hU : closure (Ioo 0 1 ×ℂ Ioo (t - N) (t + N)) = Icc 0 1 ×ℂ Icc (t - N) (t + N) := by
    rw [closure_reProdIm, closure_Ioo zero_ne_one, closure_Ioo (by linarith)]
  have hG : DiffContOnCl ℂ (fun ζ => exp (-(a * q ζ)) * f ζ) (Ioo 0 1 ×ℂ Ioo (t - N) (t + N)) :=
    ⟨fun ζ h => (hqd ζ).differentiableWithinAt.mul (hd ζ h),
      hqd.continuous.continuousOn.mul (hU ▸ hf)⟩
  have hn (ζ : ℂ) : ‖exp (-(a * q ζ)) * f ζ‖ = Real.exp (-(a * (q ζ).re)) * ‖f ζ‖ := by
    rw [norm_mul, norm_exp, neg_re, re_ofReal_mul]
  have hfr : ∀ ζ ∈ frontier (Ioo 0 1 ×ℂ Ioo (t - N) (t + N)), ‖exp (-(a * q ζ)) * f ζ‖ ≤ ε :=
      fun ζ h => by
    rw [(isOpen_Ioo.reProdIm isOpen_Ioo).frontier_eq, hU] at h
    rw [hn]
    obtain ⟨⟨hre0, hre1⟩, him0, him1⟩ := h.1
    have hq0 : 0 ≤ (q ζ).re := by
      rw [hq]
      nlinarith [sq_nonneg (ζ.im - t)]
    have hexp : Real.exp (-(a * (q ζ).re)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    rcases hre0.eq_or_lt with h3 | h3
    · have h4 : ζ = ζ.im * I := Complex.ext (by simp [← h3]) (by simp)
      have h5 := h0 ζ.im ⟨him0, him1⟩
      rw [← h4] at h5
      exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans h5
    rcases hre1.eq_or_lt with h4 | h4
    · have h6 : ζ = 1 + ζ.im * I := Complex.ext (by simp [h4]) (by simp)
      have h5 := h1 ζ.im ⟨him0, him1⟩
      rw [← h6] at h5
      exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans h5
    · have h5 : N ^ 2 ≤ (q ζ).re := by
        have h6 : (ζ.im - t) ^ 2 = N ^ 2 := by
          rcases him0.eq_or_lt with h6 | h6
          · rw [← h6]
            ring
          rcases him1.eq_or_lt with h7 | h7
          · rw [h7]
            ring
          · exact absurd ⟨⟨h3, h4⟩, h6, h7⟩ h.2
        rw [hq, h6]
        nlinarith
      have h6 : Real.exp (-(a * (q ζ).re)) ≤ ε / ρ := by
        rw [← Real.exp_log (div_pos hε (hε.trans_le hερ)), Real.exp_le_exp, ← inv_div, Real.log_inv,
          neg_le_neg_iff]
        calc M = a * N ^ 2 := by
              simp only [a]
              field_simp
          _ ≤ _ := by gcongr
      calc Real.exp (-(a * (q ζ).re)) * ‖f ζ‖ ≤ ε / ρ * ρ :=
            mul_le_mul h6 (hfρ ζ h.1) (norm_nonneg _) (div_nonneg hε.le (hε.le.trans hερ))
        _ = ε := div_mul_cancel₀ _ (hε.trans_le hερ).ne'
  have hζ' : ζ ∈ Icc 0 1 ×ℂ Icc (t - N) (t + N) := ⟨hζ, by
    show ζ.im ∈ Icc (t - N) (t + N)
    rw [hζt]
    constructor <;> linarith⟩
  have h2 := norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo 0 1).reProdIm (isBounded_Ioo (t - N) (t + N))) hG hfr (z := ζ) (hU ▸ hζ')
  rw [hn, hq, hζt, sub_self] at h2
  calc ‖f ζ‖ = Real.exp (a * (ζ.re * (1 - ζ.re) + 0 ^ 2)) *
        (Real.exp (-(a * (ζ.re * (1 - ζ.re) + 0 ^ 2))) * ‖f ζ‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (a * 1) * ε := by
        gcongr
        nlinarith [hζ.1, hζ.2]
    _ = _ := by rw [mul_one, mul_comm]

/-- If the squares of the values on the two edges lie on different sides of a line, the integrals
of the squares along the edges are finite. -/
theorem integral_norm_sq_le {c : ℝ} {l : ℂ} (hc : 0 < c)
    (hf : ContinuousOn f (Icc 0 1 ×ℂ Ici T)) (hd : DifferentiableOn ℂ f (Ioo 0 1 ×ℂ Ioi T))
    (hfρ : ∀ ζ ∈ Icc 0 1 ×ℂ Ici T, ‖f ζ‖ ≤ ρ)
    (h0 : ∀ t ≥ T, (l * f (t * I) ^ 2).re ≤ -(c * ‖f (t * I)‖ ^ 2))
    (h1 : ∀ t ≥ T, c * ‖f (1 + t * I)‖ ^ 2 ≤ (l * f (1 + t * I) ^ 2).re) {t : ℝ} (ht : T ≤ t) :
    (∫ x in T..t, ‖f (x * I)‖ ^ 2) ≤ 2 * ‖l‖ * ρ ^ 2 / c ∧
      (∫ x in T..t, ‖f (1 + x * I)‖ ^ 2) ≤ 2 * ‖l‖ * ρ ^ 2 / c := by
  have hsub : uIcc 0 1 ×ℂ uIcc T t ⊆ Icc 0 1 ×ℂ Ici T := fun z hz => by
    rw [mem_reProdIm, uIcc_of_le zero_le_one, uIcc_of_le ht] at hz
    exact ⟨hz.1, hz.2.1⟩
  have h2 : (∫ x in (0 : ℝ)..1, l * f (x + T * I) ^ 2) -
      (∫ x in (0 : ℝ)..1, l * f (x + t * I) ^ 2) + I * (∫ y in T..t, l * f (1 + y * I) ^ 2) -
        I * (∫ y in T..t, l * f (y * I) ^ 2) = 0 := by
    have h3 := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (fun ζ => l * f ζ ^ 2) (T * I) (1 + t * I) (by
        refine (continuousOn_const.mul (hf.pow 2)).mono ?_
        simpa using hsub) (by
        refine ((hd.pow 2).const_mul l).mono fun z hz => ?_
        simp only [mem_reProdIm, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_re, one_re, add_zero, mul_im, add_im, one_im, zero_add, zero_le_one,
          min_eq_left, max_eq_right, ht] at hz
        exact ⟨hz.1, hz.2.1⟩)
    simpa using h3
  have hbound {s : ℝ} (hs : T ≤ s) : ‖∫ x in (0 : ℝ)..1, l * f (x + s * I) ^ 2‖ ≤ ‖l‖ * ρ ^ 2 := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => l * f (x + s * I) ^ 2) (C := ‖l‖ * ρ ^ 2) fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        rw [norm_mul, norm_pow]
        gcongr
        exact hfρ _ ⟨by simpa using ⟨hx.1.le, hx.2⟩, by simpa using hs⟩
    simpa using h3
  have hc0 : ContinuousOn (fun y : ℝ => f (y * I)) (Ici T) :=
    hf.comp (by fun_prop) fun y hy => ⟨by simp, by simpa using hy⟩
  have hc1 : ContinuousOn (fun y : ℝ => f (1 + y * I)) (Ici T) :=
    hf.comp (by fun_prop) fun y hy => ⟨by simp, by simpa using hy⟩
  have hi {g : ℝ → ℂ} (hg : ContinuousOn g (Ici T)) :
      IntervalIntegrable g volume T t :=
    (hg.mono fun x hx => (le_min le_rfl ht).trans hx.1).intervalIntegrable
  have hi' {g : ℝ → ℂ} (hg : ContinuousOn g (Ici T)) :
      IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume T t :=
    ((hg.norm.pow 2).mono fun x hx => (le_min le_rfl ht).trans hx.1).intervalIntegrable
  have hre {g : ℝ → ℂ} (hg : ContinuousOn g (Ici T)) :
      (∫ y in T..t, l * g y ^ 2).re = ∫ y in T..t, (l * g y ^ 2).re :=
    (reCLM.intervalIntegral_comp_comm (hi (continuousOn_const.mul (hg.pow 2)))).symm
  have hi2 {g : ℝ → ℂ} (hg : ContinuousOn g (Ici T)) :
      IntervalIntegrable (fun y => (l * g y ^ 2).re) volume T t :=
    ((continuous_re.comp_continuousOn (continuousOn_const.mul (hg.pow 2))).mono fun x hx =>
      (le_min le_rfl ht).trans hx.1).intervalIntegrable
  have h3 : c * (∫ x in T..t, ‖f (1 + x * I)‖ ^ 2) ≤ (∫ y in T..t, l * f (1 + y * I) ^ 2).re := by
    rw [hre hc1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht ((hi' hc1).const_mul c) (hi2 hc1) fun x hx =>
      h1 x hx.1
  have h4 : (∫ y in T..t, l * f (y * I) ^ 2).re ≤ -(c * (∫ x in T..t, ‖f (x * I)‖ ^ 2)) := by
    rw [hre hc0, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on ht (hi2 hc0) ((hi' hc0).const_mul c).neg fun x hx =>
      h0 x hx.1
  have h5 : (∫ y in T..t, l * f (1 + y * I) ^ 2).re - (∫ y in T..t, l * f (y * I) ^ 2).re ≤
      2 * ‖l‖ * ρ ^ 2 := by
    rw [← sub_re]
    refine (re_le_norm _).trans ?_
    have h6 : ‖I * ((∫ y in T..t, l * f (1 + y * I) ^ 2) - ∫ y in T..t, l * f (y * I) ^ 2)‖ =
        ‖(∫ x in (0 : ℝ)..1, l * f (x + t * I) ^ 2) -
          ∫ x in (0 : ℝ)..1, l * f (x + T * I) ^ 2‖ := by
      congr 1
      linear_combination h2
    rw [norm_mul, norm_I, one_mul] at h6
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    linarith [hbound ht, hbound le_rfl]
  have h6 : 0 ≤ ∫ x in T..t, ‖f (x * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun x _ => by positivity
  have h7 : 0 ≤ ∫ x in T..t, ‖f (1 + x * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun x _ => by positivity
  constructor
  · rw [le_div_iff₀ hc]
    nlinarith
  · rw [le_div_iff₀ hc]
    nlinarith

/-- **Half strips near a crossing** of two curves in the plane tend to it. -/
theorem exists_forall_norm_le_of_crossing {c : ℝ} {l : ℂ} (hρ : 0 < ρ) (hc : 0 < c)
    (hf : ContinuousOn f (Icc 0 1 ×ℂ Ici T)) (hd : DifferentiableOn ℂ f (Ioo 0 1 ×ℂ Ioi T))
    (hfρ : ∀ ζ ∈ Icc 0 1 ×ℂ Ici T, ‖f ζ‖ ≤ ρ)
    (h0 : ∀ t ≥ T, (l * f (t * I) ^ 2).re ≤ -(c * ‖f (t * I)‖ ^ 2))
    (h1 : ∀ t ≥ T, c * ‖f (1 + t * I)‖ ^ 2 ≤ (l * f (1 + t * I) ^ 2).re)
    (hu0 : UniformContinuousOn (fun t : ℝ => f (t * I)) (Ici T))
    (hu1 : UniformContinuousOn (fun t : ℝ => f (1 + t * I)) (Ici T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → R ≤ ζ.im → ‖f ζ‖ ≤ ε := by
  set δ := min (ε / 2) ρ
  have hδ : 0 < δ := lt_min (half_pos hε) hρ
  obtain ⟨R₀, hR₀, hf₀⟩ := exists_forall_norm_le_of_integral_le hu0
    (fun t ht => (integral_norm_sq_le hc hf hd hfρ h0 h1 ht).1) hδ
  obtain ⟨R₁, hR₁, hf₁⟩ := exists_forall_norm_le_of_integral_le hu1
    (fun t ht => (integral_norm_sq_le hc hf hd hfρ h0 h1 ht).2) hδ
  set M := Real.log (ρ / δ)
  have hM : 0 ≤ M := Real.log_nonneg ((one_le_div hδ).2 (min_le_right _ _))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set N := M / Real.log 2 + 1 with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (by positivity)
  refine ⟨max R₀ R₁ + N, fun ζ hζ hζR => ?_⟩
  have hsub : Icc (0 : ℝ) 1 ×ℂ Icc (ζ.im - N) (ζ.im + N) ⊆ Icc 0 1 ×ℂ Ici T := fun z hz =>
    ⟨hz.1, by
      have h2 := hz.2.1
      have h3 := le_max_left R₀ R₁
      show T ≤ z.im
      linarith⟩
  have h2 := norm_le_of_edges (by positivity : 0 < N) hδ (min_le_right _ _) (hf.mono hsub)
    (hd.mono fun z hz => ⟨hz.1, by
      have h2 := hz.2.1
      have h3 := le_max_left R₀ R₁
      show T < z.im
      linarith⟩) (fun z hz => hfρ z (hsub hz))
    (fun s hs => hf₀ s (by linarith [hs.1, le_max_left R₀ R₁]))
    (fun s hs => hf₁ s (by linarith [hs.1, le_max_right R₀ R₁])) hζ rfl
  have h3 : M / N ^ 2 ≤ Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : M ≤ Real.log 2 * N := by
      rw [hN, mul_add, mul_div_cancel₀ _ hlog.ne']
      linarith
    nlinarith
  calc ‖f ζ‖ ≤ δ * Real.exp (M / N ^ 2) := h2
    _ ≤ ε / 2 * Real.exp (Real.log 2) := by
        gcongr
        exact min_le_left _ _
    _ = ε := by
        rw [Real.exp_log two_pos]
        ring

end FloerAnalysis
