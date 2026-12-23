import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Integrals of shrinking bumps near a zero of an analytic function

Let `a` be analytic at `t₀`, with a zero of finite order `m` there, and let `b` be a continuous
function with compact support. As `n → ∞` the function `b (2 ^ n * a t)` is concentrated near `t₀`
on the scale `2 ^ (-n / m)`, and its integrals against an analytic function have an expansion in
powers of `2 ^ (-n)` with rational exponents.

## Main definitions

* `FloerAnalysis.GenericCurves.HasRationalExpansion`

## Main results

* `FloerAnalysis.GenericCurves.eventually_hasRationalExpansion_integral`
* `FloerAnalysis.GenericCurves.HasRationalExpansion.eq_zero_of_irrational`
-/

open Set Filter Topology MeasureTheory Asymptotics

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The finite linear combinations of the sequences `2 ^ (-n q)` with rational `q`. -/
def rationalPowers : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ (range fun (q : ℚ) (n : ℕ) => (2 : ℝ) ^ (-(n * q : ℝ)))

/-- The sequence has an expansion in powers of `2 ^ (-n)` with rational exponents, up to errors of
every exponential order. -/
def HasRationalExpansion (Z : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, ∃ P ∈ rationalPowers,
    (fun n => Z n - P n) =o[atTop] fun n : ℕ => (2 : ℝ) ^ (-(n * x))

/-- Powers of `2 ^ (-n)` with a larger exponent are negligible. -/
lemma tendsto_two_rpow_mul {y q : ℝ} (h : y < q) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * y) * 2 ^ (-(n * q))) atTop (𝓝 0) := by
  have h1 : (2 : ℝ) ^ (y - q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 h)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).congr fun n => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
  ring_nf

namespace HasRationalExpansion

variable {Z W : ℕ → ℝ}

/-- Expansions in rational powers can be added. -/
theorem add (hZ : HasRationalExpansion Z) (hW : HasRationalExpansion W) :
    HasRationalExpansion fun n => Z n + W n := fun x => by
  obtain ⟨P, hP, h1⟩ := hZ x
  obtain ⟨Q, hQ, h2⟩ := hW x
  refine ⟨P + Q, add_mem hP hQ, (h1.add h2).congr_left fun n => ?_⟩
  simp only [Pi.add_apply]
  ring

/-- The negative of a sequence with an expansion in rational powers has one. -/
theorem neg (hZ : HasRationalExpansion Z) : HasRationalExpansion fun n => -Z n := fun x => by
  obtain ⟨P, hP, h1⟩ := hZ x
  refine ⟨-P, neg_mem hP, h1.neg_left.congr_left fun n => ?_⟩
  simp only [Pi.neg_apply]
  ring

/-- An expansion depends on the late terms of the sequence alone. -/
theorem congr (hZ : HasRationalExpansion Z) (h : Z =ᶠ[atTop] W) : HasRationalExpansion W :=
  fun x => by
  obtain ⟨P, hP, h1⟩ := hZ x
  exact ⟨P, hP, h1.congr' (h.sub EventuallyEq.rfl) EventuallyEq.rfl⟩

/-- The zero sequence has an expansion. -/
theorem zero : HasRationalExpansion fun _ => 0 := fun _ =>
  ⟨0, zero_mem _, by simp⟩

/-- A sequence with a rational expansion has no leading term with an irrational exponent. -/
theorem eq_zero_of_irrational {x C : ℝ} (hx : Irrational x) (hZ : HasRationalExpansion Z)
    (hW : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * x) * W n) atTop (𝓝 C))
    (h : ∀ᶠ n in atTop, Z n + W n = 0) : C = 0 := by
  obtain ⟨P, hP, h1⟩ := hZ x
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hP
  set P : ℕ → ℝ := c.sum fun q r => r • fun n : ℕ => (2 : ℝ) ^ (-(n * q : ℝ)) with hPdef
  have hPn : ∀ n, P n = ∑ q ∈ c.support, c q * (2 : ℝ) ^ (-(n * q : ℝ)) := fun n => by
    simp [hPdef, Finsupp.sum]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * x) * (P n + W n)) atTop (𝓝 0) := by
    refine (h1.neg_left.tendsto_div_nhds_zero).congr' ?_
    filter_upwards [h] with n hn
    rw [Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    congr 1
    linear_combination -hn
  -- the coefficient at the smallest exponent
  have h3 : ∀ y : ℝ, (∀ q ∈ c.support, y ≤ q) → Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * y) * P n)
      atTop (𝓝 (∑ q ∈ c.support, if (q : ℝ) = y then c q else 0)) := fun y hy => by
    simp only [hPn, Finset.mul_sum]
    refine tendsto_finsetSum _ fun q hq => ?_
    split_ifs with h4
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [h4, mul_left_comm, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · have h5 := (tendsto_two_rpow_mul (lt_of_le_of_ne (hy q hq) (Ne.symm h4))).const_mul (c q)
      rw [mul_zero] at h5
      exact h5.congr fun n => mul_left_comm _ _ _
  by_cases hq : ∃ q ∈ c.support, (q : ℝ) < x
  · exfalso
    obtain ⟨q₀, hq₀, hmin⟩ := c.support.exists_min_image id ⟨_, hq.choose_spec.1⟩
    have hq₀x : (q₀ : ℝ) < x := by
      obtain ⟨q, hqs, hqx⟩ := hq
      exact lt_of_le_of_lt (by exact_mod_cast hmin q hqs) hqx
    have h4 := h3 q₀ fun q hq => by exact_mod_cast hmin q hq
    simp only [Rat.cast_inj, Finset.sum_ite_eq', hq₀, if_true] at h4
    refine Finsupp.mem_support_iff.1 hq₀ (tendsto_nhds_unique h4 ?_)
    have h5 := (tendsto_two_rpow_mul hq₀x).mul (h2.sub hW)
    rw [zero_mul] at h5
    refine h5.congr fun n => ?_
    have h6 : (2 : ℝ) ^ (-(n * x)) * (2 : ℝ) ^ (n * x) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    linear_combination (2 : ℝ) ^ (n * q₀ : ℝ) * P n * h6
  · push Not at hq
    have h4 := h3 x hq
    rw [Finset.sum_eq_zero fun q _ => if_neg fun h => hx ⟨q, h⟩] at h4
    refine tendsto_nhds_unique hW ?_
    have h5 := h2.sub h4
    rw [sub_zero] at h5
    exact h5.congr fun n => by ring

end HasRationalExpansion

/-- Near a zero of finite order `m` there is a coordinate whose `m`-th power is the function, up to
a constant factor. -/
private lemma exists_root_coordinate {a : ℝ → ℝ} {t₀ : ℝ} (ha : AnalyticAt ℝ a t₀) (h0 : a t₀ = 0)
    (hne : ¬ ∀ᶠ t in 𝓝 t₀, a t = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ σ : ℝ, σ ≠ 0 ∧ ∃ s φ : ℝ → ℝ, ContinuousAt s t₀ ∧ s t₀ = 0 ∧
      AnalyticAt ℝ φ 0 ∧ φ 0 = t₀ ∧ (∀ᶠ t in 𝓝 t₀, φ (s t) = t) ∧
      ∀ᶠ y in 𝓝 0, a (φ y) = σ * y ^ m := by
  obtain ⟨g, hg, hg0, hag⟩ := ha.analyticOrderAt_ne_top.1 fun h => hne (analyticOrderAt_eq_top.1 h)
  set m := analyticOrderNatAt a t₀
  have hm : m ≠ 0 := fun h => hg0 <| by
    have h1 : a t₀ = (t₀ - t₀) ^ m • g t₀ := hag.self_of_nhds
    rw [h0, h, pow_zero, one_smul] at h1
    exact h1.symm
  set σ := g t₀
  have hgσ : AnalyticAt ℝ (fun t => g t / σ) t₀ := hg.div_const
  have h1 : g t₀ / σ = 1 := div_self hg0
  have hk : AnalyticAt ℝ (fun t => Real.exp (Real.log (g t / σ) / m)) t₀ :=
    ((hgσ.log (by rw [h1]; exact one_pos)).div_const).rexp'
  set s : ℝ → ℝ := fun t => (t - t₀) * Real.exp (Real.log (g t / σ) / m) with hs
  have hsa : AnalyticAt ℝ s t₀ := (analyticAt_id.sub analyticAt_const).mul hk
  have hs0 : s t₀ = 0 := by simp [hs]
  have hsd : deriv s t₀ = 1 := by
    have h2 := ((hasDerivAt_id t₀).sub_const t₀).mul hk.differentiableAt.hasDerivAt
    simp only [id, sub_self, zero_mul, add_zero, one_mul, h1, Real.log_one, zero_div,
      Real.exp_zero] at h2
    exact h2.deriv
  have hsd0 : deriv s t₀ ≠ 0 := by rw [hsd]; exact one_ne_zero
  obtain ⟨φ, hφa, hφ0, hleft, hright⟩ : ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ φ 0 = t₀ ∧
      (∀ᶠ t in 𝓝 t₀, φ (s t) = t) ∧ ∀ᶠ y in 𝓝 0, s (φ y) = y := by
    have h2 := hsa.analyticAt_localInverse hsd0
    have h3 := hsa.hasStrictDerivAt.eventually_left_inverse hsd0
    have h4 := hsa.hasStrictDerivAt.eventually_right_inverse hsd0
    have h5 := h3.self_of_nhds
    rw [hs0] at h2 h4 h5
    exact ⟨_, h2, h5, h3, h4⟩
  refine ⟨m, Nat.pos_of_ne_zero hm, σ, hg0, s, φ, hsa.continuousAt, hs0, hφa, hφ0, hleft, ?_⟩
  have hφ : Tendsto φ (𝓝 0) (𝓝 t₀) := by simpa only [hφ0] using hφa.continuousAt.tendsto
  have hpos : ∀ᶠ t in 𝓝 t₀, 0 < g t / σ :=
    hgσ.continuousAt.eventually (lt_mem_nhds (one_pos.trans_eq h1.symm))
  filter_upwards [hright, hφ.eventually hag, hφ.eventually hpos] with y hy h3 h4
  rw [h3]
  conv_rhs => rw [← hy]
  rw [hs]
  simp only [mul_pow, smul_eq_mul]
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm), Real.exp_log h4]
  field_simp

/-- The expansion in a coordinate in which the function is a power, to the right of the zero. -/
private lemma hasRationalExpansion_pow_of_pos {G b : ℝ → ℝ} (hG : AnalyticAt ℝ G 0)
    (hb : Continuous b) (hbc : HasCompactSupport b) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0)
    {w : ℝ} (hw : 0 < w) :
    HasRationalExpansion fun n => ∫ y in (0 : ℝ)..w, G y * b (2 ^ n * (σ * y ^ m)) := by
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support hbc
  -- beyond `X` the bump vanishes
  set X : ℝ := max 1 (R / |σ| + 1) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hbX : ∀ x : ℝ, X < x → b (σ * x ^ m) = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    have hx1 : 1 ≤ x := hX1.trans hx.le
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hx1)] at h1
    have h2 : R / |σ| < x ^ m := ((lt_add_one _).trans_le (le_max_right _ _)).trans
      (hx.trans_le (le_self_pow₀ hx1 hm.ne'))
    rw [div_lt_iff₀' (abs_pos.2 hσ)] at h2
    exact absurd h1 (not_le.2 h2)
  -- the scale of the bump
  set h : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(n * (1 / m : ℝ))) with hh
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  have hhm : ∀ n, 2 ^ n * h n ^ m = 1 := fun n => by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [hh, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]
    field_simp
    simp
  have hlim : Tendsto h atTop (𝓝 0) := by
    have : (0 : ℝ) < 1 / m := by positivity
    simpa [hh] using tendsto_two_rpow_mul this
  have hscale : ∀ᶠ n in atTop, ∫ y in (0 : ℝ)..w, G y * b (2 ^ n * (σ * y ^ m)) =
      h n * ∫ x in (0 : ℝ)..X, G (h n * x) * b (σ * x ^ m) := by
    filter_upwards [hlim.eventually (gt_mem_nhds (div_pos hw (zero_lt_one.trans_le hX1)))] with n hn
    have h1 : X ≤ w / h n := by
      rw [le_div_iff₀ (hpos n), mul_comm]
      exact ((lt_div_iff₀ (zero_lt_one.trans_le hX1)).1 hn).le
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := w / h n)
      (fun y => G y * b (2 ^ n * (σ * y ^ m))) (h n)
    rw [mul_zero, mul_div_cancel₀ _ (hpos n).ne'] at h2
    rw [← h2, smul_eq_mul]
    congr 1
    have h3 : ∀ x, G (h n * x) * b (2 ^ n * (σ * (h n * x) ^ m)) = G (h n * x) * b (σ * x ^ m) :=
      fun x => by
        congr 2
        rw [mul_pow]
        linear_combination σ * x ^ m * hhm n
    simp only [h3]
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le
      (zero_le_one.trans hX1)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right h1) fun x hx => ?_
    rw [hbX x (not_le.1 fun h => hx.2 ⟨hx.1.1, h⟩), mul_zero]
  intro x
  obtain ⟨p, hp⟩ := hG
  obtain ⟨N, hN⟩ := exists_nat_gt (m * x)
  set β : ℕ → ℝ := fun j => ∫ x in (0 : ℝ)..X, x ^ j * b (σ * x ^ m) with hβ
  have hhj (n j : ℕ) : (2 : ℝ) ^ (-(n * (((j + 1) / m : ℚ) : ℝ))) = h n ^ (j + 1) := by
    rw [hh, ← Real.rpow_mul_natCast two_pos.le]
    congr 1
    push_cast
    ring
  refine ⟨∑ j ∈ Finset.range N, (p.coeff j * β j) • fun n : ℕ =>
      (2 : ℝ) ^ (-(n * (((j + 1) / m : ℚ) : ℝ))),
    sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
  obtain ⟨C, hC0, hC⟩ := (hp.isBigO_sub_partialSum_pow N).exists_nonneg
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.bound.and (hp.analyticAt.eventually_analyticAt.mono fun y hy => hy.continuousAt))
  have hbound : ∀ᶠ n in atTop, ‖(∫ y in (0 : ℝ)..w, G y * b (2 ^ n * (σ * y ^ m))) -
      (∑ j ∈ Finset.range N, (p.coeff j * β j) • fun n : ℕ =>
        (2 : ℝ) ^ (-(n * (((j + 1) / m : ℚ) : ℝ)))) n‖ ≤ C * X ^ N * M * X * ‖h n ^ (N + 1)‖ := by
    filter_upwards [hscale, hlim.eventually (gt_mem_nhds (div_pos hρ (zero_lt_one.trans_le hX1)))]
      with n hn hnρ
    have hX0 : 0 ≤ X := zero_le_one.trans hX1
    have hmem : ∀ x ∈ uIcc 0 X, h n * x ∈ Metric.ball (0 : ℝ) ρ := fun x hx => by
      rw [uIcc_of_le hX0] at hx
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (mul_nonneg (hpos n).le hx.1)]
      exact (mul_le_mul_of_nonneg_left hx.2 (hpos n).le).trans_lt
        ((lt_div_iff₀ (zero_lt_one.trans_le hX1)).1 hnρ)
    have hb' : Continuous fun x => b (σ * x ^ m) := by fun_prop
    have hsum : (∑ j ∈ Finset.range N, (p.coeff j * β j) • fun n : ℕ =>
        (2 : ℝ) ^ (-(n * (((j + 1) / m : ℚ) : ℝ)))) n =
        h n * ∫ x in (0 : ℝ)..X, p.partialSum N (h n * x) * b (σ * x ^ m) := by
      simp only [FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous fun x =>
        (h n * x) ^ j * p.coeff j * b (σ * x ^ m)).intervalIntegrable _ _, Finset.mul_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hhj, hβ, pow_succ]
      simp only [mul_pow]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hn, hsum, ← mul_sub, ← intervalIntegral.integral_sub]
    · have h1 : ∀ x ∈ uIoc 0 X, ‖G (h n * x) * b (σ * x ^ m) -
          p.partialSum N (h n * x) * b (σ * x ^ m)‖ ≤ C * (h n * X) ^ N * M := fun x hx => by
        have h2 := (hball _ (hmem x (uIoc_subset_uIcc hx))).1
        rw [uIoc_of_le hX0] at hx
        have h3 : 0 ≤ h n * x := mul_nonneg (hpos n).le hx.1.le
        rw [zero_add, norm_pow, norm_norm, Real.norm_of_nonneg h3] at h2
        rw [← sub_mul, norm_mul]
        refine mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left ?_ hC0)) (hM _) (norm_nonneg _)
          (mul_nonneg hC0 (pow_nonneg (mul_nonneg (hpos n).le hX0) _))
        exact pow_le_pow_left₀ h3 (mul_le_mul_of_nonneg_left hx.2 (hpos n).le) _
      have h4 := mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_of_norm_le_const h1) (hpos n).le
      rw [norm_mul, Real.norm_of_nonneg (hpos n).le, norm_pow, Real.norm_of_nonneg (hpos n).le]
      refine h4.trans_eq ?_
      rw [sub_zero, abs_of_nonneg hX0]
      ring
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (fun x hx => ?_) hb'.continuousOn)
      exact ((hball _ (hmem x hx)).2.comp (f := fun x => h n * x)
        (by fun_prop)).continuousWithinAt
    · exact ((p.partialSum_continuous N).comp (by fun_prop) |>.mul hb').intervalIntegrable _ _
  refine (IsBigO.of_bound _ hbound).trans_isLittleO ?_
  refine isLittleO_of_tendsto (fun n h => absurd h (Real.rpow_pos_of_pos two_pos _).ne') ?_
  have h5 : x < (N + 1 : ℝ) / m := by
    rw [lt_div_iff₀ (by exact_mod_cast hm), mul_comm]
    linarith
  refine (tendsto_two_rpow_mul h5).congr fun n => ?_
  have h6 := hhj n N
  push_cast at h6
  rw [← h6, Real.rpow_neg two_pos.le (n * x), div_inv_eq_mul, mul_comm]

/-- The expansion in a coordinate in which the function is a power. -/
private lemma hasRationalExpansion_pow {G b : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) (hb : Continuous b)
    (hbc : HasCompactSupport b) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : σ ≠ 0) (w : ℝ) :
    HasRationalExpansion fun n => ∫ y in (0 : ℝ)..w, G y * b (2 ^ n * (σ * y ^ m)) := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hG' : AnalyticAt ℝ (fun y => G (-y)) 0 :=
      AnalyticAt.fun_comp (by rwa [neg_zero]) analyticAt_id.neg
    refine (hasRationalExpansion_pow_of_pos hG' hb hbc hm
      (mul_ne_zero hσ (pow_ne_zero m (neg_ne_zero.2 one_ne_zero))) (neg_pos.2 hw)).neg.congr
      (.of_forall fun n => ?_)
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := -w)
      fun y => G y * b (2 ^ n * (σ * y ^ m))
    rw [neg_neg, neg_zero] at h1
    refine Eq.trans ?_ (intervalIntegral.integral_symm w 0).symm
    rw [← h1]
    refine congrArg Neg.neg (intervalIntegral.integral_congr fun y _ => ?_)
    rw [neg_pow y, mul_assoc σ]
  · simpa using HasRationalExpansion.zero
  · exact hasRationalExpansion_pow_of_pos hG hb hbc hm hσ hw

/-- Near a zero of finite order of an analytic function `a` the integrals of an analytic function
against the bumps `b (2 ^ n * a t)` have expansions in rational powers of `2 ^ (-n)`. -/
theorem eventually_hasRationalExpansion_integral {a e b : ℝ → ℝ} {t₀ : ℝ} (ha : AnalyticAt ℝ a t₀)
    (he : AnalyticAt ℝ e t₀) (h0 : a t₀ = 0) (hne : ¬ ∀ᶠ t in 𝓝 t₀, a t = 0) (hb : Continuous b)
    (hbc : HasCompactSupport b) :
    ∀ᶠ v in 𝓝 t₀, HasRationalExpansion fun n => ∫ t in t₀..v, e t * b (2 ^ n * a t) := by
  obtain ⟨m, hm, σ, hσ, s, φ, hs, hs0, hφ, hφ0, hleft, haφ⟩ := exists_root_coordinate ha h0 hne
  have hφt : Tendsto φ (𝓝 0) (𝓝 t₀) := by simpa only [hφ0] using hφ.continuousAt.tendsto
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (haφ.and (hφ.eventually_analyticAt.and (hφt.eventually
      (ha.eventually_analyticAt.and he.eventually_analyticAt))))
  have hsv : ∀ᶠ v in 𝓝 t₀, s v ∈ Metric.ball (0 : ℝ) ρ :=
    hs.eventually (hs0 ▸ Metric.ball_mem_nhds _ hρ)
  filter_upwards [hleft, hsv] with v hv hvρ
  have hG : AnalyticAt ℝ (fun y => e (φ y) * deriv φ y) 0 :=
    (AnalyticAt.fun_comp (by rwa [hφ0]) hφ).mul hφ.deriv
  refine (hasRationalExpansion_pow hG hb hbc hm hσ (s v)).congr (.of_forall fun n => ?_)
  have hmem : ∀ y ∈ uIcc 0 (s v), y ∈ Metric.ball (0 : ℝ) ρ := fun y hy =>
    (convex_ball (0 : ℝ) ρ).ordConnected.uIcc_subset (Metric.mem_ball_self hρ) hvρ hy
  have h1 := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := s v) (f := φ) (f' := deriv φ)
    (g := fun t => e t * b (2 ^ n * a t))
    (fun y hy => (hball y (hmem y hy)).2.1.differentiableAt.hasDerivAt)
    (fun y hy => (hball y (hmem y hy)).2.1.deriv.continuousAt.continuousWithinAt) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨-, -, h2, h3⟩ := hball y (hmem y hy)
      exact (h3.continuousAt.mul (hb.continuousAt.comp
        (continuousAt_const.mul h2.continuousAt))).continuousWithinAt)
  rw [hφ0, hv] at h1
  refine Eq.trans (intervalIntegral.integral_congr fun y hy => ?_) h1
  simp only [Function.comp_apply, (hball y (hmem y hy)).1]
  ring

end FloerAnalysis.GenericCurves
