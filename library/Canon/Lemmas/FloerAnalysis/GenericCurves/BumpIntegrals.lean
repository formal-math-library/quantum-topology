import Canon.Lemmas.FloerAnalysis.GenericCurves.BumpExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrals of shrinking bumps along a line

Let `a` and `e` be real functions on the line, `a` analytic where it is small, and let `b` be a
bump on the positive half-line. Suppose that near `-∞` both are exponential, with exponents whose
quotient is irrational. The integral of `e t * b (2 ^ n * a t)` is the sum of a part near `-∞`
that decays like `2 ^ (-n)` to that quotient, of parts near the zeros of `a` that have expansions
in rational powers of `2 ^ (-n)`, and of a part near `∞`. So if all late integrals vanish, the
leading coefficient of `e` at `-∞` is zero.

## Main result

* `FloerAnalysis.GenericCurves.leading_coefficient_eq_zero`
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {a e b : ℝ → ℝ} {lam mu A E : ℝ}

/-- In an exponential coordinate a bump is bounded and vanishes near `∞`, uniformly in the
factor. -/
private lemma exists_bump_bound (hb : Continuous b) (hbc : HasCompactSupport b) (hlam : 0 < lam)
    (hA : 0 < A) : ∃ M S : ℝ, 0 ≤ M ∧ ∀ x ≥ A, ∀ s : ℝ,
      |b (x * Real.exp (lam * s))| ≤ (Iic S).indicator (fun _ => M) s := by
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support hbc
  refine ⟨M, Real.log (max R 1 / A) / lam, (norm_nonneg _).trans (hM 0), fun x hx s => ?_⟩
  by_cases hs : s ∈ Iic (Real.log (max R 1 / A) / lam)
  · rw [indicator_of_mem hs]
    exact hM _
  · rw [indicator_of_notMem hs, abs_nonpos_iff]
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    have hpos : 0 < max R 1 / A := div_pos (zero_lt_one.trans_le (le_max_right _ _)) hA
    have h2 := (div_lt_iff₀' hlam).1 (not_le.1 hs)
    rw [Real.log_lt_iff_lt_exp hpos, div_lt_iff₀' hA] at h2
    have h3 := h2.trans_le (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
    exact absurd ((le_abs_self _).trans h1) (not_le.2 ((le_max_left _ _).trans_lt h3))

/-- A bump in an exponential coordinate, times an exponential weight, is integrable. -/
private lemma integrable_exp_mul_bump (hb : Continuous b) (hbc : HasCompactSupport b)
    (hlam : 0 < lam) (hmu : 0 < mu) (hA : 0 < A) :
    Integrable fun s => Real.exp (mu * s) * b (A * Real.exp (lam * s)) := by
  obtain ⟨M, S, -, h⟩ := exists_bump_bound hb hbc hlam hA
  have h1 : IntegrableOn (fun s => Real.exp (mu * s) * M) (Iic S) :=
    (integrableOn_exp_mul_Iic hmu S).mul_const M
  refine (h1.integrable_indicator measurableSet_Iic).mono' ?_ (.of_forall fun s => ?_)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h A le_rfl s) (Real.exp_pos _).le).trans_eq ?_
  simp only [indicator_apply]
  split_ifs <;> simp

/-- A bump in an exponential coordinate has positive integral against an exponential weight. -/
private lemma integral_exp_mul_bump_pos (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    (hbc : HasCompactSupport b) (hb1 : ∃ x, 0 < x ∧ b x ≠ 0) (hlam : 0 < lam) (hmu : 0 < mu)
    (hA : 0 < A) : 0 < ∫ s, Real.exp (mu * s) * b (A * Real.exp (lam * s)) := by
  have hc : Continuous fun s => Real.exp (mu * s) * b (A * Real.exp (lam * s)) := by fun_prop
  rw [integral_pos_iff_support_of_nonneg
    (fun s => mul_nonneg (Real.exp_pos _).le (hb0 _)) (integrable_exp_mul_bump hb hbc hlam hmu hA)]
  refine hc.isOpen_support.measure_pos _ ?_
  obtain ⟨x, hx, hbx⟩ := hb1
  refine ⟨Real.log (x / A) / lam, mul_ne_zero (Real.exp_pos _).ne' ?_⟩
  rwa [mul_div_cancel₀ _ hlam.ne', Real.exp_log (div_pos hx hA), mul_div_cancel₀ _ hA.ne']

/-- Where the coordinate and the density are exponential, the integral against the bump
`b (2 ^ n * a t)` decays with the quotient of the exponents. -/
private lemma eventually_tendsto_tail (hb : Continuous b) (hbc : HasCompactSupport b)
    (hlam : 0 < lam) (hmu : 0 < mu) (hA : 0 < A)
    (ha : Tendsto (fun t => a t * Real.exp (-(lam * t))) atBot (𝓝 A))
    (he : Tendsto (fun t => e t * Real.exp (-(mu * t))) atBot (𝓝 E))
    (hF : ∀ᶠ n : ℕ in atTop, Continuous fun t => e t * b (2 ^ n * a t)) :
    ∀ᶠ L in atBot, (∀ᶠ n : ℕ in atTop, IntegrableOn (fun t => e t * b (2 ^ n * a t)) (Iic L)) ∧
      Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * (mu / lam)) * ∫ t in Iic L, e t * b (2 ^ n * a t)) atTop
        (𝓝 (E * ∫ s, Real.exp (mu * s) * b (A * Real.exp (lam * s)))) := by
  obtain ⟨M, S, hM0, hM⟩ := exists_bump_bound hb hbc hlam (half_pos hA)
  obtain ⟨L₀, hL₀⟩ := eventually_atBot.1 ((ha.eventually (lt_mem_nhds (half_lt_self hA))).and
    (he.norm.eventually (gt_mem_nhds (lt_add_one ‖E‖))))
  filter_upwards [eventually_le_atBot L₀] with L hL
  -- the integrand in the exponential coordinate
  have hFt : ∀ (n : ℕ) (t : ℝ), e t * b (2 ^ n * a t) =
      e t * Real.exp (-(mu * t)) * Real.exp (mu * t) *
        b (a t * Real.exp (-(lam * t)) * Real.exp (lam * (t + n * (Real.log 2 / lam)))) :=
    fun n t => by
      have h1 : Real.exp (-(mu * t)) * Real.exp (mu * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-(lam * t)) * Real.exp (lam * (t + n * (Real.log 2 / lam))) = 2 ^ n := by
        have h3 : -(lam * t) + lam * (t + n * (Real.log 2 / lam)) = n * Real.log 2 := by
          field_simp
          ring
        rw [← Real.exp_add, h3, Real.exp_nat_mul, Real.exp_log two_pos]
      rw [mul_assoc (e t), h1, mul_one, mul_assoc (a t), h2, mul_comm (a t)]
  have hbound : ∀ (n : ℕ), ∀ t ≤ L, ‖e t * b (2 ^ n * a t)‖ ≤ (‖E‖ + 1) * Real.exp (mu * t) *
      (Iic S).indicator (fun _ => M) (t + n * (Real.log 2 / lam)) := fun n t ht => by
    obtain ⟨h1, h2⟩ := hL₀ t (ht.trans hL)
    rw [hFt, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos (mu * t)).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2.le (Real.exp_pos _).le) (hM _ h1.le _)
      (norm_nonneg _) (by positivity)
  have hM' : ∀ s, (Iic S).indicator (fun _ => M) s ≤ M := fun s =>
    indicator_le_self' (fun _ _ => hM0) s
  refine ⟨hF.mono fun n hn => ?_, ?_⟩
  · refine Integrable.mono' (g := fun t => (‖E‖ + 1) * Real.exp (mu * t) * M)
      (((integrableOn_exp_mul_Iic hmu L).const_mul _).mul_const M) hn.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact (hbound n t ht).trans (mul_le_mul_of_nonneg_left (hM' _) (by positivity))
  · -- shift the variable
    set G : ℕ → ℝ → ℝ := fun n s => (2 : ℝ) ^ (n * (mu / lam)) *
      (Iic L).indicator (fun t => e t * b (2 ^ n * a t)) (s - n * (Real.log 2 / lam)) with hG
    have h1 : ∀ n, ∫ s, G n s = (2 : ℝ) ^ (n * (mu / lam)) * ∫ t in Iic L, e t * b (2 ^ n * a t) :=
      fun n => by
        rw [hG, integral_const_mul, integral_sub_right_eq_self,
          integral_indicator measurableSet_Iic]
    simp only [← h1]
    rw [← integral_const_mul]
    have h2 : ∀ (n : ℕ) (s : ℝ), (2 : ℝ) ^ (n * (mu / lam)) *
        Real.exp (mu * (s - n * (Real.log 2 / lam))) = Real.exp (mu * s) := fun n s => by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have hg : IntegrableOn (fun s => (‖E‖ + 1) * Real.exp (mu * s) * M) (Iic S) :=
      ((integrableOn_exp_mul_Iic hmu S).const_mul _).mul_const M
    refine tendsto_integral_filter_of_dominated_convergence _
      (hF.mono fun n hn => ?_) (.of_forall fun n => .of_forall fun s => ?_)
      (hg.integrable_indicator measurableSet_Iic) (.of_forall fun s => ?_)
    · exact (((hn.measurable.indicator measurableSet_Iic).comp
        (measurable_id.sub_const _)).const_mul _).aestronglyMeasurable
    · rw [hG, norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
      by_cases hs : s - n * (Real.log 2 / lam) ∈ Iic L
      · rw [indicator_of_mem hs]
        refine (mul_le_mul_of_nonneg_left (hbound n _ hs)
          (Real.rpow_pos_of_pos two_pos _).le).trans_eq ?_
        rw [sub_add_cancel]
        simp only [indicator_apply]
        split_ifs
        · rw [← h2 n s]
          ring
        · simp
      · rw [indicator_of_notMem hs, norm_zero, mul_zero]
        exact indicator_nonneg (fun s _ => by positivity) s
    · have h3 : Tendsto (fun n : ℕ => s - n * (Real.log 2 / lam)) atTop atBot := by
        have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log 2 / lam)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos (Real.log_pos one_lt_two) hlam)
        exact (tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp h4)).congr
          fun n => (sub_eq_add_neg _ _).symm
      have h5 := ((he.comp h3).mul_const (Real.exp (mu * s))).mul
        ((hb.tendsto _).comp ((ha.comp h3).mul_const (Real.exp (lam * s))))
      rw [← mul_assoc]
      refine h5.congr' ?_
      filter_upwards [h3.eventually (eventually_le_atBot L)] with n hn
      rw [hG]
      simp only [indicator_of_mem (show s - n * (Real.log 2 / lam) ∈ Iic L from hn)]
      rw [hFt, sub_add_cancel, ← h2 n s]
      simp only [Function.comp_apply]
      ring

/-- If a function is analytic where it is small and does not vanish identically, its zeros are
isolated. -/
private lemma not_eventually_eq_zero {r : ℝ} (hr : 0 < r) (hcont : Continuous fun t => |a t|)
    (han : ∀ t, |a t| < r → AnalyticAt ℝ a t) (hne : ∃ t, a t ≠ 0) (t : ℝ) :
    ¬ ∀ᶠ s in 𝓝 t, a s = 0 := by
  intro ht
  have hself : ∀ t, (∀ᶠ s in 𝓝 t, a s = 0) → a t = 0 := fun t h => h.self_of_nhds
  have hW : IsClopen {t | ∀ᶠ s in 𝓝 t, a s = 0} := by
    refine ⟨isClosed_of_closure_subset fun t ht => ?_, isOpen_setOfPred_eventually_nhds⟩
    have h0 : a t = 0 := by
      have h1 : closure {t | ∀ᶠ s in 𝓝 t, a s = 0} ⊆ {t | |a t| = 0} :=
        closure_minimal (fun s hs => abs_eq_zero.2 (hself s hs))
          (isClosed_eq hcont continuous_const)
      exact abs_eq_zero.1 (h1 ht)
    refine (han t (by rwa [h0, abs_zero])).eventually_eq_zero_or_eventually_ne_zero.resolve_right
      fun h => ?_
    obtain ⟨s, hs, hsW⟩ := mem_closure_iff_nhds.1 ht _ (eventually_nhdsWithin_iff.1 h)
    by_cases hst : s = t
    · rw [hst] at hsW
      obtain ⟨z, hz, hz'⟩ := (h.and (Eventually.filter_mono nhdsWithin_le_nhds hsW)).exists
      exact hz hz'
    · exact hs hst (hself s hsW)
  obtain ⟨s, hs⟩ := hne
  have h1 := hW.eq_univ ⟨t, ht⟩
  exact hs (hself s (h1 ▸ mem_univ s : s ∈ {t | ∀ᶠ s in 𝓝 t, a s = 0}))

/-- The bumps `b (2 ^ n * x)` vanish in the end where `|x|` is bounded below. -/
private lemma eventually_bump_eq_zero (hbc : HasCompactSupport b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, c ≤ |x| → b (2 ^ n * x) = 0 := by
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall 0
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop
    (R / c)] with n hn x hx
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := mem_closedBall_zero_iff.1 (hR h)
  rw [norm_mul, norm_pow, Real.norm_ofNat, Real.norm_eq_abs] at h1
  have h2 := (div_lt_iff₀ hc).1 hn
  exact absurd h1 (not_le.2 (h2.trans_le (mul_le_mul_of_nonneg_left hx (by positivity))))

/-- The integrals over a compact interval have expansions in rational powers of `2 ^ (-n)`. -/
private lemma hasRationalExpansion_interval {r : ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hr : 0 < r) (hcont : Continuous fun t => |a t|)
    (han : ∀ t, |a t| < r → AnalyticAt ℝ a t ∧ AnalyticAt ℝ e t) (hne : ∃ t, a t ≠ 0)
    (hF : ∀ᶠ n : ℕ in atTop, Continuous fun t => e t * b (2 ^ n * a t)) (u v : ℝ) :
    HasRationalExpansion fun n => ∫ t in u..v, e t * b (2 ^ n * a t) := by
  have hadd : ∀ x y z : ℝ, HasRationalExpansion (fun n => ∫ t in x..y, e t * b (2 ^ n * a t)) →
      HasRationalExpansion (fun n => ∫ t in y..z, e t * b (2 ^ n * a t)) →
      HasRationalExpansion fun n => ∫ t in x..z, e t * b (2 ^ n * a t) := fun x y z h1 h2 =>
    (h1.add h2).congr <| hF.mono fun n hn => intervalIntegral.integral_add_adjacent_intervals
      (hn.intervalIntegrable _ _) (hn.intervalIntegrable _ _)
  have hsymm : ∀ x y : ℝ, HasRationalExpansion (fun n => ∫ t in x..y, e t * b (2 ^ n * a t)) →
      HasRationalExpansion fun n => ∫ t in y..x, e t * b (2 ^ n * a t) := fun x y h =>
    h.neg.congr (.of_forall fun n => (intervalIntegral.integral_symm _ _).symm)
  have hloc : ∀ x : ℝ, ∀ᶠ y in 𝓝 x,
      HasRationalExpansion fun n => ∫ t in x..y, e t * b (2 ^ n * a t) := fun x => by
    by_cases hx : a x = 0
    · obtain ⟨h1, h2⟩ := han x (by rwa [hx, abs_zero])
      exact eventually_hasRationalExpansion_integral h1 h2 hx
        (not_eventually_eq_zero hr hcont (fun t ht => (han t ht).1) hne x) hb hbc
    · have hc := half_pos (abs_pos.2 hx)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hx))))
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      refine HasRationalExpansion.zero.congr ?_
      filter_upwards [eventually_bump_eq_zero hbc hc] with n hn
      refine (intervalIntegral.integral_zero_ae (.of_forall fun t ht => ?_)).symm
      have h1 := (convex_ball x δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hy
        (uIoc_subset_uIcc ht)
      rw [hn _ (hball t h1).le, mul_zero]
  have hclopen : IsClopen
      {y | HasRationalExpansion fun n => ∫ t in u..y, e t * b (2 ^ n * a t)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · filter_upwards [hloc y] with z hz hz'
      exact hy (hadd _ _ _ hz' (hsymm _ _ hz))
    · filter_upwards [hloc y] with z hz
      exact hadd _ _ _ hy hz
  have h1 := hclopen.eq_univ ⟨u, by simpa using HasRationalExpansion.zero⟩
  exact (h1 ▸ mem_univ v :
    v ∈ {y | HasRationalExpansion fun n => ∫ t in u..y, e t * b (2 ^ n * a t)})

/-- The integrands are continuous in the end. -/
private lemma eventually_continuous_bump {r : ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hr : 0 < r) (hcont : Continuous fun t => |a t|)
    (han : ∀ t, |a t| < r → AnalyticAt ℝ a t ∧ AnalyticAt ℝ e t) :
    ∀ᶠ n : ℕ in atTop, Continuous fun t => e t * b (2 ^ n * a t) := by
  filter_upwards [eventually_bump_eq_zero hbc (half_pos hr)] with n hn
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases lt_or_ge |a t| r with ht | ht
  · exact (han t ht).2.continuousAt.mul
      (hb.continuousAt.comp (continuousAt_const.mul (han t ht).1.continuousAt))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds ((half_lt_self hr).trans_le ht))]
      with s hs
    rw [hn _ hs.le, mul_zero]

/-- If the integrals against all late bumps vanish and the part near `∞` vanishes or decays with
another irrational exponent, the leading coefficient at `-∞` is zero. -/
private lemma leading_coefficient_eq_zero_of_pos {r : ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    (hbc : HasCompactSupport b) (hb1 : ∃ x, 0 < x ∧ b x ≠ 0) (hr : 0 < r)
    (hcont : Continuous fun t => |a t|)
    (han : ∀ t, |a t| < r → AnalyticAt ℝ a t ∧ AnalyticAt ℝ e t) (hlam : 0 < lam) (hmu : 0 < mu)
    (hA : 0 < A) (ha : Tendsto (fun t => a t * Real.exp (-(lam * t))) atBot (𝓝 A))
    (he : Tendsto (fun t => e t * Real.exp (-(mu * t))) atBot (𝓝 E))
    (hirr : Irrational (mu / lam))
    (htop : (∀ᶠ t in atTop, ∀ᶠ n : ℕ in atTop, ∀ s ≥ t, e s * b (2 ^ n * a s) = 0) ∨
      ∃ lam' mu' A' E' : ℝ, 0 < lam' ∧ 0 < mu' ∧ 0 < A' ∧ E' ≠ 0 ∧
        Tendsto (fun t => a t * Real.exp (lam' * t)) atTop (𝓝 A') ∧
        Tendsto (fun t => e t * Real.exp (mu' * t)) atTop (𝓝 E') ∧ Irrational (mu' / lam') ∧
        mu' / lam' ≠ mu / lam)
    (hint : ∀ᶠ n : ℕ in atTop, ∫ t, e t * b (2 ^ n * a t) = 0) : E = 0 := by
  have hF := eventually_continuous_bump hb hbc hr hcont han
  have hne : ∃ t, a t ≠ 0 := by
    obtain ⟨t, ht⟩ := (ha.eventually (lt_mem_nhds hA)).exists
    exact ⟨t, fun h => by simp [h] at ht⟩
  obtain ⟨L, hL, hLlim⟩ := (eventually_tendsto_tail hb hbc hlam hmu hA ha he hF).exists
  have hK := integral_exp_mul_bump_pos hb hb0 hbc hb1 hlam hmu hA
  -- the three parts of the integral
  have hsplit : ∀ L', (∀ᶠ n : ℕ in atTop, IntegrableOn (fun t => e t * b (2 ^ n * a t)) (Ioi L')) →
      ∀ᶠ n : ℕ in atTop, (∫ t in L..L', e t * b (2 ^ n * a t)) +
        ((∫ t in Iic L, e t * b (2 ^ n * a t)) + ∫ t in Ioi L', e t * b (2 ^ n * a t)) = 0 :=
    fun L' hL' => by
      filter_upwards [hF, hL, hL', hint] with n h1 h2 h3 h4
      have h5 : IntegrableOn (fun t => e t * b (2 ^ n * a t)) (Ioi L) :=
        (h1.continuousOn.integrableOn_uIcc.union h3).mono_set fun t ht => by
          by_cases h : t ≤ L'
          · exact Or.inl (mem_uIcc_of_le (le_of_lt ht) h)
          · exact Or.inr (not_le.1 h)
      rw [← h4, ← intervalIntegral.integral_Iic_add_Ioi h2 h5,
        ← intervalIntegral.integral_interval_add_Ioi h5 h3]
      ring
  have hmid : ∀ L', HasRationalExpansion fun n => ∫ t in L..L', e t * b (2 ^ n * a t) := fun L' =>
    hasRationalExpansion_interval hb hbc hr hcont han hne hF L L'
  rcases htop with htop | ⟨lam', mu', A', E', hlam', hmu', hA', hE', ha', he', hirr', hne'⟩
  · obtain ⟨L', hL'⟩ := htop.exists
    have h1 : ∀ᶠ n : ℕ in atTop, ∫ t in Ioi L', e t * b (2 ^ n * a t) = 0 := hL'.mono fun n hn =>
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => hn t (le_of_lt ht)
    have h2 := (hmid L').eq_zero_of_irrational hirr (hLlim.congr' (h1.mono fun n hn => by
      rw [← add_zero (∫ t in Iic L, e t * b (2 ^ n * a t)), ← hn])) (hsplit L' (hL'.mono fun n hn =>
        (integrableOn_zero (ε' := ℝ)).congr_fun (fun t ht => (hn t (le_of_lt ht)).symm)
          measurableSet_Ioi))
    exact (mul_eq_zero.1 h2).resolve_right hK.ne'
  · have ha'' : Tendsto (fun t => a (-t) * Real.exp (-(lam' * t))) atBot (𝓝 A') := by
      simpa only [Function.comp_def, mul_neg] using ha'.comp tendsto_neg_atBot_atTop
    have he'' : Tendsto (fun t => e (-t) * Real.exp (-(mu' * t))) atBot (𝓝 E') := by
      simpa only [Function.comp_def, mul_neg] using he'.comp tendsto_neg_atBot_atTop
    obtain ⟨L', hL', hLlim'⟩ := (eventually_tendsto_tail hb hbc hlam' hmu' hA' ha'' he''
      (hF.mono fun n hn => hn.comp continuous_neg)).exists
    have hK' := integral_exp_mul_bump_pos hb hb0 hbc hb1 hlam' hmu' hA'
    have h1 : ∀ n : ℕ, ∫ t in Iic L', e (-t) * b (2 ^ n * a (-t)) =
        ∫ t in Ioi (-L'), e t * b (2 ^ n * a t) := fun n =>
      integral_comp_neg_Iic L' fun t => e t * b (2 ^ n * a t)
    simp only [h1] at hLlim'
    have h2 : ∀ᶠ n : ℕ in atTop, IntegrableOn (fun t => e t * b (2 ^ n * a t)) (Ioi (-L')) :=
      hL'.mono fun n hn => by
        have h3 := IntegrableOn.comp_neg_Ici (c := -L') (by rwa [neg_neg])
          (f := fun t => e (-t) * b (2 ^ n * a (-t)))
        simp only [neg_neg] at h3
        exact h3.mono_set Ioi_subset_Ici_self
    -- the part with the larger exponent is negligible
    have hsmall : ∀ {x y C : ℝ} {T : ℕ → ℝ}, y < x →
        Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * x) * T n) atTop (𝓝 C) →
        Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * y) * T n) atTop (𝓝 0) := fun {x y C T} hxy h => by
      have h3 := (tendsto_two_rpow_mul hxy).mul h
      rw [zero_mul] at h3
      refine h3.congr fun n => ?_
      have h4 : (2 : ℝ) ^ (-(n * x)) * (2 : ℝ) ^ (n * x) = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      linear_combination (2 : ℝ) ^ (n * y) * T n * h4
    rcases lt_or_gt_of_ne hne' with h | h
    · exfalso
      have h3 := (hsmall h hLlim).add hLlim'
      simp only [← mul_add, zero_add] at h3
      exact mul_ne_zero hE' hK'.ne' ((hmid _).eq_zero_of_irrational hirr' h3 (hsplit _ h2))
    · have h3 := hLlim.add (hsmall h hLlim')
      simp only [← mul_add, add_zero] at h3
      exact (mul_eq_zero.1 ((hmid _).eq_zero_of_irrational hirr h3 (hsplit _ h2))).resolve_right
        hK.ne'

/-- Let the function `a` be exponential near `-∞` and let `e` be exponential there with an
irrational quotient of the exponents. If the integrals of `e` against all late bumps
`b (± 2 ^ n * a t)` vanish, the leading coefficient of `e` is zero. -/
theorem leading_coefficient_eq_zero {a e b : ℝ → ℝ} {r lam mu A E : ℝ} (hb : Continuous b)
    (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioi 0)
    (hb1 : ∃ x, b x ≠ 0) (hr : 0 < r) (hcont : Continuous fun t => |a t|)
    (han : ∀ t, |a t| < r → AnalyticAt ℝ a t ∧ AnalyticAt ℝ e t) (hlam : 0 < lam) (hmu : 0 < mu)
    (hA : A ≠ 0) (ha : Tendsto (fun t => a t * Real.exp (-(lam * t))) atBot (𝓝 A))
    (he : Tendsto (fun t => e t * Real.exp (-(mu * t))) atBot (𝓝 E))
    (hirr : Irrational (mu / lam))
    (htop : (∀ᶠ t in atTop, r ≤ |a t| ∨ e t = 0) ∨ ∃ lam' mu' A' E' : ℝ, 0 < lam' ∧ 0 < mu' ∧
      A' ≠ 0 ∧ E' ≠ 0 ∧ Tendsto (fun t => a t * Real.exp (lam' * t)) atTop (𝓝 A') ∧
      Tendsto (fun t => e t * Real.exp (mu' * t)) atTop (𝓝 E') ∧ Irrational (mu' / lam') ∧
      mu' / lam' ≠ mu / lam)
    (hint : ∀ ε : ℝ, |ε| = 1 → ∀ᶠ n : ℕ in atTop, ∫ t, e t * b (ε * 2 ^ n * a t) = 0) :
    E = 0 := by
  obtain ⟨ε, hε1, hεA⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * A := by
    rcases lt_or_gt_of_ne hA with h | h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  have habs : ∀ t, |ε * a t| = |a t| := fun t => by rw [abs_mul, hε1, one_mul]
  have hb1' : ∃ x, 0 < x ∧ b x ≠ 0 := by
    obtain ⟨x, hx⟩ := hb1
    exact ⟨x, hbs (subset_tsupport b hx), hx⟩
  refine leading_coefficient_eq_zero_of_pos (a := fun t => ε * a t) (A := ε * A) hb hb0 hbc hb1' hr
    (by simpa only [habs] using hcont) (fun t ht => ?_) hlam hmu hεA ?_ he hirr ?_ ?_
  · rw [habs] at ht
    exact ⟨analyticAt_const.mul (han t ht).1, (han t ht).2⟩
  · simpa only [mul_assoc] using ha.const_mul ε
  · rcases htop with h | ⟨lam', mu', A', E', hlam', hmu', hA', hE', ha', he', h⟩
    · left
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h
      filter_upwards [eventually_ge_atTop t₀] with t ht
      filter_upwards [eventually_bump_eq_zero hbc hr] with n hn s hs
      rcases ht₀ s (ht.trans hs) with h | h
      · rw [hn _ (by rwa [habs]), mul_zero]
      · rw [h, zero_mul]
    have ha'' : Tendsto (fun t => ε * a t * Real.exp (lam' * t)) atTop (𝓝 (ε * A')) := by
      simpa only [mul_assoc] using ha'.const_mul ε
    have hεA' : ε * A' ≠ 0 := mul_ne_zero (fun h => by simp [h] at hε1) hA'
    rcases lt_or_gt_of_ne hεA' with h' | h'
    · -- the coordinate is negative near `∞`
      left
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (ha''.eventually (gt_mem_nhds h'))
      filter_upwards [eventually_ge_atTop t₀] with t ht
      refine .of_forall fun n s hs => ?_
      have h1 : ε * a s < 0 := neg_of_mul_neg_left (ht₀ s (ht.trans hs)) (Real.exp_pos _).le
      have h2 : b (2 ^ n * (ε * a s)) = 0 := image_eq_zero_of_notMem_tsupport fun h2 =>
        (mul_neg_of_pos_of_neg (by positivity) h1).not_gt (hbs h2)
      rw [h2, mul_zero]
    · exact .inr ⟨lam', mu', ε * A', E', hlam', hmu', h', hE', ha'', he', h⟩
  · refine (hint ε hε1).mono fun n hn => ?_
    rw [← hn]
    simp only [mul_left_comm, mul_assoc]

end FloerAnalysis.GenericCurves
