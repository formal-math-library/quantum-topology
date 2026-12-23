import Canon.Lemmas.ComplementaryLemmas.FigureEight.RateBound
import Canon.Lemmas.ComplementaryLemmas.FigureEight.SaddleSum

/-!
# Habiro's sum for the figure-eight knot

For small `u` with `Re u > 0` Habiro's sum for the figure-eight knot at `q = exp ((u + 2πi) / N)`
grows as a nonzero constant times `√N` times the exponential of `N` times the rate of the terms at
its critical point.

## Main definitions

* `ComplementaryLemmas.FigureEight.term`: the terms of the sum.

## Main results

* `ComplementaryLemmas.FigureEight.exists_tendsto_sum_term`: the growth of the sum.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace ComplementaryLemmas.FigureEight

variable {u : ℂ}

/-- Near `1` the factors are at most `1`. -/
theorem exists_norm_factor_le_one : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → ∀ x ∈ Icc (49 / 50 : ℝ) 1,
    ‖factor u x‖ ≤ 1 := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ x ∈ Icc (49 / 50 : ℝ) 1, ‖factor u x‖ < 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have c : ContinuousAt (fun p : ℂ × ℝ => ‖factor p.1 p.2‖) (0, x) := by
      unfold factor angle
      fun_prop
    refine c.eventually_lt_const ?_
    have hπ := Real.pi_lt_four
    have hπ0 := Real.pi_pos
    have h2 : factor 0 x = ((2 - 2 * Real.cos (2 * π * (1 - x)) : ℝ) : ℂ) := by
      have h3 : Real.cos (2 * π * (1 - x)) = Real.cos (2 * π * x) := by
        rw [← Real.cos_two_pi_sub]
        ring_nf
      have h4 := two_cos (2 * π * x)
      rw [factor, angle, h3, show (0 + 2 * (π : ℂ) * I) * x = 2 * π * x * I by ring, exp_zero,
        neg_zero, exp_zero]
      push_cast
      rw [← neg_mul]
      linear_combination h4
    have h5 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (1 - x))
    have h6 := Real.cos_le_one (2 * π * (1 - x))
    have h7 : 2 * π * (1 - x) ≤ 1 / 5 := by nlinarith [hx.1]
    have h8 : 0 ≤ 2 * π * (1 - x) := by nlinarith [hx.2]
    show ‖factor 0 x‖ < 1
    rw [h2, norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨ε, hε, fun u hu x hx => (h u (mem_ball_zero_iff.2 hu) x hx).le⟩

/-- The term of index `j` of Habiro's sum for the figure-eight knot at
`q = exp ((u + 2πi) / N)`. -/
def term (u : ℂ) (N j : ℕ) : ℂ := ∏ i ∈ Finset.range j, factor u ((i + 1 : ℕ) / N)

theorem ofReal_mem_strip {x : ℝ} (hu : 0 < u.re) (h0 : 0 ≤ x) (h1 : x < 1) : (x : ℂ) ∈ strip u := by
  constructor
  · rw [sub_re, re_mul_ofReal, angle_re]
    nlinarith
  · rw [add_re, re_mul_ofReal, angle_re]
    nlinarith

/-- After the index `49 N / 50` the terms decrease. -/
theorem norm_term_le (hf : ∀ x ∈ Icc (49 / 50 : ℝ) 1, ‖factor u x‖ ≤ 1) {N j k : ℕ}
    (hj : 49 / 50 * (N : ℝ) ≤ j) (hjk : j ≤ k) (hk : k ≤ N) : ‖term u N k‖ ≤ ‖term u N j‖ := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have h1 := hf ((k + 1 : ℕ) / N) ⟨(le_div_iff₀ hN).2 (hj.trans (Nat.cast_le.2 (by omega))),
      (div_le_one hN).2 (Nat.cast_le.2 hk)⟩
    rw [term, Finset.prod_range_succ, norm_mul]
    rw [ofReal_div, ofReal_natCast, ofReal_natCast] at h1
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (ih (by omega))

/-- **Away from the saddle the terms are exponentially smaller.** -/
theorem exists_norm_term_le {δ : ℝ} (hu : 0 < u.re)
    (hδ : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∉ Ioo (4 / 5 : ℝ) (43 / 50) →
      (termRate u x).re ≤ (termRate u (saddle u)).re - δ)
    (hf : ∀ x ∈ Icc (49 / 50 : ℝ) 1, ‖factor u x‖ ≤ 1) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k < N, (k : ℝ) / N ∉ Ioo (4 / 5 : ℝ) (43 / 50) →
      ‖term u N k‖ ≤ Real.exp (N * ((termRate u (saddle u)).re - δ) + C) := by
  have hZ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (0 : ℝ) (99 / 100)) :=
    isCompact_Icc.image continuous_ofReal
  have hZ' : (fun x : ℝ => (x : ℂ)) '' Icc (0 : ℝ) (99 / 100) ⊆ strip u := by
    rintro _ ⟨x, hx, rfl⟩
    exact ofReal_mem_strip hu hx.1 (by linarith [hx.2])
  obtain ⟨C, hC⟩ := exists_norm_exp_le hZ (tendstoUniformlyOn_termExponent hu hZ hZ')
    ((continuousOn_termConst u).mono hZ')
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 100] with N hN hN100 k hk hkx
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  -- up to `99 N / 100`
  have key : ∀ j < N, (j : ℝ) / N ≤ 99 / 100 → (j : ℝ) / N ∉ Ioo (4 / 5 : ℝ) (43 / 50) →
      ‖term u N j‖ ≤ Real.exp (N * ((termRate u (saddle u)).re - δ) + C) := fun j hj hj1 hj2 => by
    have h1 := hN ((j / N : ℝ) : ℂ) ⟨_, ⟨by positivity, hj1⟩, rfl⟩
    have h2 := hδ (j / N) (by positivity) (by linarith) hj2
    rw [ofReal_div, ofReal_natCast, ofReal_natCast, exp_termExponent hu hj] at h1
    rw [ofReal_div, ofReal_natCast, ofReal_natCast] at h2
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left h2 hN0.le
    linarith
  rcases le_or_gt ((k : ℝ) / N) (99 / 100) with h | h
  · exact key k hk h hkx
  · -- beyond
    set j := ⌈49 / 50 * (N : ℝ)⌉₊ with hj
    have h1 : 49 / 50 * (N : ℝ) ≤ j := Nat.le_ceil _
    have h2 : (j : ℝ) < 49 / 50 * N + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (100 : ℝ) ≤ N := by exact_mod_cast hN100
    have h4 : (j : ℝ) ≤ 99 / 100 * N := by linarith
    have h5 := (lt_div_iff₀ hN0).1 h
    have h6 : j ≤ k := by
      have : (j : ℝ) < k := by linarith
      exact_mod_cast this.le
    refine (norm_term_le hf h1 h6 hk.le).trans
      (key j (by omega) ((div_le_iff₀ hN0).2 h4) fun h7 => ?_)
    have h8 := (div_lt_iff₀ hN0).1 h7.2
    linarith

theorem tendsto_ceil_mul_div {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => (⌈a * (N : ℝ)⌉₊ : ℝ) / N) atTop (𝓝 a) :=
  (tendsto_nat_ceil_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

/-- **The terms near the saddle.** -/
theorem exists_tendsto_sum_Ico : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re → ∃ γ ≠ 0,
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Ico ⌈4 / 5 * (N : ℝ)⌉₊ ⌈43 / 50 * (N : ℝ)⌉₊,
      exp (termExponent u N (k / N))) / ((√N : ℝ) * exp (N * termRate u (saddle u)))) atTop
        (𝓝 γ) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_saddle_mem
  obtain ⟨ε₂, hε₂, h2⟩ := exists_rate_le
  obtain ⟨ε₃, hε₃, h3⟩ := exists_region
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 1000)), by positivity, fun u hu hu0 => ?_⟩
  simp only [lt_min_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  obtain ⟨⟨hθ1, hθ2⟩, hx₀, ⟨hv1, hv2⟩, h0⟩ := h1 u hu1 hu0
  obtain ⟨hline, hrect⟩ := h2 u hu2 hu0
  have hx₀' := abs_le.1 hx₀
  have hr := (le_abs_self _).trans (abs_re_le_norm u)
  have hπ := Real.pi_gt_three
  have hv : 0 < (saddle u).im := pos_of_mul_pos_right (by linarith) (by linarith : 0 ≤ (angle u).im)
  have hsK : (saddle u).re ∈ Icc (3 / 4 : ℝ) (7 / 8) := ⟨by linarith, by linarith⟩
  have hv3 : (saddle u).im < ε₃ := by
    have := mul_le_mul_of_nonneg_right hθ1 hv.le
    linarith
  obtain ⟨g1, g2, -, -, g3⟩ := h3 u (saddle u) hu3 ⟨(saddle u).re, hsK, by
    rw [dist_eq_norm, sub_eq_iff_eq_add'.2 (re_add_im (saddle u)).symm, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_of_nonneg hv.le]
    exact hv3⟩
  have hbw : ∀ y, -(u.re / 112) ≤ y → -(u.re / 8) < (angle u).im * y := fun y hy => by
    have i1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ (angle u).im by linarith)
    have i2 := mul_le_mul_of_nonneg_right hθ2 (show 0 ≤ u.re / 112 by linarith)
    linarith
  set R := Icc (3 / 4 : ℝ) (7 / 8) ×ℂ Icc (-(u.re / 112)) (saddle u).im with hR
  have hsub : R ⊆ strip u := fun z hz => by
    rw [← re_add_im z]
    exact mem_strip hz.1 hu0 (hbw _ hz.2.1)
      ((mul_le_mul_of_nonneg_left hz.2.2 (by linarith)).trans hv2)
  refine ⟨_, ?_, tendsto_sum_exp_div (f := termRate u) (c := termConst u) (h := termExponent u)
    (g := rateSlope u) (H := rateCurvature u (saddle u)) (κ := 3 / 2) (E := 32 * u.re ^ 2)
    (α' := 4 / 5) (β' := 43 / 50) hv (by positivity) (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (re_add_im _).symm hR
    ((eventually_gt_atTop 0).mono fun N hN => (differentiableOn_termExponent hu0 hN).mono hsub)
    (tendstoUniformlyOn_termExponent hu0 (isCompact_Icc.reProdIm isCompact_Icc) hsub)
    ((continuousOn_termConst u).mono hsub) ?_ (hasDerivAt_rateSlope g1 g2) h0 (by linarith) hline
    (fun x hx y hy => hrect x hx y hy.2 (hbw y hy.1)) ?_ ?_ ?_ (tendsto_ceil_mul_div (by norm_num))
    (tendsto_ceil_mul_div (by norm_num))⟩
  · refine mul_ne_zero (exp_ne_zero _) fun h => ?_
    rw [cpow_eq_zero_iff, div_eq_zero_iff, neg_eq_zero, div_eq_zero_iff] at h
    rcases h.1 with h | h | h
    · exact Real.pi_ne_zero (ofReal_eq_zero.1 h)
    · rw [h, zero_re] at g3
      linarith
    · exact two_ne_zero h
  · exact ((isOpen_strip u).eventually_mem (hsub ⟨hsK, ⟨by linarith, le_rfl⟩⟩)).mono fun z hz =>
      hasDerivAt_termRate hu0 hz
  · nlinarith
  · nlinarith
  · nlinarith

/-- **The sum of the terms.** -/
theorem exists_tendsto_sum_term : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re → ∃ γ ≠ 0,
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, term u N k) /
      ((√N : ℝ) * exp (N * termRate u (saddle u)))) atTop (𝓝 γ) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_tendsto_sum_Ico
  obtain ⟨ε₂, hε₂, δ, hδ, h2⟩ := exists_rate_le_sub
  obtain ⟨ε₃, hε₃, h3⟩ := exists_norm_factor_le_one
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun u hu hu0 => ?_⟩
  simp only [lt_min_iff] at hu
  obtain ⟨γ, hγ, hlim⟩ := h1 u hu.1 hu0
  obtain ⟨C, hC⟩ := exists_norm_term_le hu0 (h2 u hu.2.1 hu0) (h3 u hu.2.2)
  refine ⟨γ, hγ, ?_⟩
  have hrest : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N \ Finset.Ico ⌈4 / 5 * (N : ℝ)⌉₊ ⌈43 / 50 * (N : ℝ)⌉₊, term u N k) /
        ((√N : ℝ) * exp (N * termRate u (saddle u)))) atTop (𝓝 0) := by
    have hb := (tendsto_mul_exp_neg hδ).const_mul (Real.exp C)
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hC, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hP := Real.exp_pos (N * (termRate u (saddle u)).re)
    have e0 : ((N : ℂ) * termRate u (saddle u)).re = N * (termRate u (saddle u)).re := by simp
    rw [norm_div, norm_mul, norm_real, Complex.norm_exp, e0,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) hP (le_mul_of_one_le_left hP.le
      (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hN0)))).trans ((div_le_iff₀' hP).2 ?_)
    refine (norm_sum_le_of_le _ fun k hk => hN k ?_ ?_).trans ?_
    · exact Finset.mem_range.1 (Finset.mem_sdiff.1 hk).1
    · exact fun h => (Finset.mem_sdiff.1 hk).2 (Finset.mem_Ico.2
        ⟨Nat.ceil_le.2 ((lt_div_iff₀ hN').1 h.1).le, Nat.lt_ceil.2 ((div_lt_iff₀ hN').1 h.2)⟩)
    · have hcard :
          ((Finset.range N \ Finset.Ico ⌈4 / 5 * (N : ℝ)⌉₊ ⌈43 / 50 * (N : ℝ)⌉₊).card : ℝ) ≤ N :=
        Nat.cast_le.2
          ((Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range N))
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)).trans_eq ?_
      rw [show N * ((termRate u (saddle u)).re - δ) + C =
        N * (termRate u (saddle u)).re + C + -(N * δ) by ring, Real.exp_add, Real.exp_add]
      ring
  refine (zero_add γ ▸ hrest.add hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN0
  have hsub : Finset.Ico ⌈4 / 5 * (N : ℝ)⌉₊ ⌈43 / 50 * (N : ℝ)⌉₊ ⊆ Finset.range N := fun k hk => by
    have h4 := Nat.lt_ceil.1 (Finset.mem_Ico.1 hk).2
    have h5 : (k : ℝ) < N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact Finset.mem_range.2 (by exact_mod_cast h5)
  rw [← add_div, ← Finset.sum_sdiff hsub]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [exp_termExponent hu0 (Finset.mem_range.1 (hsub hk)), term]

end ComplementaryLemmas.FigureEight
