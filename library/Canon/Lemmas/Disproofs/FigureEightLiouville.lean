import Canon.Lemmas.VolumeConjecture.FigureEightGrowth
import Canon.Lemmas.VolumeConjecture.FigureEightLimit
import Canon.Lemmas.VolumeConjecture.LimitValue
import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.Topology.Baire.Lemmas

/-!
# The figure-eight knot at irrational numbers close to rational ones

Let `S_N(a)` be the value of the `N`-th coloured Jones polynomial of the figure-eight knot at
`exp (2πi a / N)`, a real number.  For almost every `a` near `1` it grows exponentially with `N`,
at a rate bounded below.  For a rational number `a ≠ 1` near `1` there are arbitrarily large `N`
with `N / a` an integer, and then `|S_N(a)| ≤ N`.  As `S_N(a)` is continuous in `a`, the set of
the `a` near `1` at which both kinds of `N` occur infinitely often is, by Baire's theorem, a dense
intersection of open sets.  It contains irrational numbers arbitrarily close to `1`, and for these
`log |S_N(a)| / N` has no limit.

## Main results

* `Disproofs.exists_irrational_frequently_figureEightSum`: in every neighbourhood of `1`
  there is an irrational `a` with both kinds of `N`.
* `Disproofs.exists_irrational_not_tendsto_figureEightSum`: in every neighbourhood of `1`
  there is an irrational `a` for which `2πa / N · log |S_N(a)|` has no limit.
-/

open Real Filter Topology VolumeConjecture

namespace Disproofs

/-- Every interval of positive numbers contains an irrational number `a` such that
`log ‖N/a‖ / N → 0`, where `‖x‖` is the distance from `x` to the nearest integer. -/
theorem exists_irrational_tendsto_log_abs_sub_round {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ a ∈ Set.Ioo u v, Irrational a ∧
      Tendsto (fun N : ℕ => log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0) := by
  -- almost every `b` is badly approximated; take one with `1 / b` in the interval
  have hv : 0 < v := hu.trans huv
  have hlt : v⁻¹ < u⁻¹ := (inv_lt_inv₀ hv hu).2 huv
  obtain ⟨b, ⟨hb1, hb2⟩, hb, hirr⟩ : ∃ b ∈ Set.Ioo v⁻¹ u⁻¹, ¬ LiouvilleWith 3 b ∧ Irrational b := by
    by_contra! hcon
    have hnull : MeasureTheory.volume (Set.Ioo v⁻¹ u⁻¹) = 0 := by
      refine MeasureTheory.measure_mono_null (t := {b | ¬ (¬ LiouvilleWith 3 b ∧ Irrational b)})
        (fun b hb h => hcon b hb h.1 h.2) ?_
      have h1 : ∀ᵐ b : ℝ, ¬ LiouvilleWith 3 b :=
        ae_not_liouvilleWith.mono fun b h => h 3 (by norm_num)
      have h2 : ∀ᵐ b : ℝ, Irrational b := by
        rw [MeasureTheory.ae_iff]
        refine Set.Countable.measure_zero ?_ _
        exact (Set.countable_range ((↑) : ℚ → ℝ)).mono fun b hb => not_not.1 hb
      exact h1.and h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have hb0 : 0 < b := (inv_pos.2 hv).trans hb1
  refine ⟨b⁻¹, ⟨lt_inv_of_lt_inv₀ hb0 hb2, inv_lt_of_inv_lt₀ hv hb1⟩, hirr.inv, ?_⟩
  simp only [div_inv_eq_mul]
  -- the distance is eventually at least `N ^ (-2)`
  have hlow : ∀ᶠ N : ℕ in atTop, ((N : ℝ) ^ 2)⁻¹ ≤ |(N : ℝ) * b - round ((N : ℝ) * b)| := by
    have h1 := not_frequently.1 (not_exists.1 hb 1)
    filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hne : b ≠ (round ((N : ℝ) * b) : ℤ) / N := by
      intro h
      exact hirr ⟨(round ((N : ℝ) * b) : ℚ) / N, by push_cast; exact h.symm⟩
    have h2 : 1 / (N : ℝ) ^ (3 : ℝ) ≤ |b - (round ((N : ℝ) * b) : ℤ) / N| :=
      not_lt.1 fun hlt => hN ⟨_, hne, hlt⟩
    have h3 : (N : ℝ) * b - round ((N : ℝ) * b) = N * (b - (round ((N : ℝ) * b) : ℤ) / N) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos hN']
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hN'.le)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hlim : Tendsto (fun N : ℕ => -2 * (log (N : ℝ) / N)) atTop (𝓝 0) := by
    simpa using tendsto_log_natCast_div_natCast.const_mul (-2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hlow, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have h := log_le_log (by positivity) hN
    rw [log_inv, log_pow] at h
    push_cast at h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le
  · refine Eventually.of_forall fun N => ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (log_nonpos (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))) (Nat.cast_nonneg N)

/-- Habiro's sum for the figure-eight knot is a continuous function of `a`. -/
theorem continuous_figureEightSum (N : ℕ) : Continuous fun a : ℝ => figureEightSum a N := by
  unfold figureEightSum figureEightProd figureEightFactor
  fun_prop

/-- For a rational number `a = p / m ≠ 1` with `|a - 1| ≤ 1/10` there are arbitrarily large `N`,
the multiples of `p`, at which Habiro's sum is at most `N` in absolute value. -/
theorem exists_abs_figureEightSum_le {r : ℚ} (h1 : r ≠ 1) (hr : |(r : ℝ) - 1| ≤ 1 / 10) (n : ℕ) :
    ∃ N : ℕ, n ≤ N ∧ 0 < N ∧ |figureEightSum r N| ≤ N := by
  have hr0 : (0 : ℝ) < r := by
    have := (abs_le.1 hr).1
    linarith
  have hrQ : 0 < r := by exact_mod_cast hr0
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hrQ).le
  have hp0 : 0 < p := by
    have := Rat.num_pos.2 hrQ
    omega
  -- `N = p k` with `k` large, so that `N / r = m k`
  set k := n + 27 with hk
  have hrp : (r : ℝ) * r.den = p := by
    have h := Rat.mul_den_eq_num r
    rw [hp] at h
    exact_mod_cast h
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hk' : (0 : ℝ) < k := by positivity
  have hN27 : k ≤ p * k := Nat.le_mul_of_pos_left k hp0
  refine ⟨p * k, by omega, by omega, ?_⟩
  have hN' : (0 : ℝ) < ((p * k : ℕ) : ℝ) := by push_cast; positivity
  obtain ⟨-, hhi⟩ := figureEightSum_bounds hr (N := p * k) (by omega)
  -- the factor number `k |p - m|` is zero
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ((i : ℝ) + 1) = k * |(p : ℝ) - r.den| := by
    have hne : (p : ℤ) ≠ r.den := by
      intro h
      apply h1
      rw [← Rat.num_div_den r, hp]
      have h2 : ((p : ℤ) : ℚ) = ((r.den : ℤ) : ℚ) := by exact_mod_cast h
      have h3 : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      show ((Int.ofNat p : ℤ) : ℚ) / ((r.den : ℕ) : ℚ) = 1
      rw [show (Int.ofNat p : ℤ) = (p : ℤ) from rfl, h2]
      push_cast at h3 ⊢
      exact div_self h3
    have hpos : 0 < k * ((p : ℤ) - r.den).natAbs :=
      Nat.mul_pos (by omega) (Int.natAbs_pos.2 (sub_ne_zero.2 hne))
    refine ⟨k * ((p : ℤ) - r.den).natAbs - 1, ?_⟩
    have h4 : ((k * ((p : ℤ) - r.den).natAbs - 1 : ℕ) : ℝ) + 1 =
        ((k * ((p : ℤ) - r.den).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h4]
    push_cast [Nat.cast_natAbs]
    rfl
  have hang : ((i : ℝ) + 1) * (π * r / ((p * k : ℕ) : ℝ)) = π * |(r : ℝ) - 1| := by
    have e : (r : ℝ) - 1 = ((p : ℝ) - r.den) / r.den := by
      rw [← hrp]
      field_simp
    rw [hi, e, abs_div, abs_of_pos hden]
    push_cast
    rw [← hrp]
    field_simp
  have hzero : figureEightFactor r (p * k) (i + 1) = 0 := by
    rw [figureEightFactor_eq]
    push_cast at hang ⊢
    rw [hang]
    ring
  have hmem : i ∈ Finset.range (figureEightIndex r (p * k)) := by
    rw [Finset.mem_range, figureEightIndex, ← Nat.succ_le_iff, Nat.succ_eq_add_one]
    have hη : 0 < π * r / ((p * k : ℕ) : ℝ) := by positivity
    have hθ := (figureEightAngle_mem hr).2
    have hy := (pi_mul_abs_sub_one_mem hr).2
    have hpi := pi_pos
    rw [Nat.le_floor_iff (div_nonneg (by linarith) hη.le), le_div_iff₀ hη]
    push_cast at hang ⊢
    rw [hang]
    linarith
  have hprod : figureEightProd r (p * k) (figureEightIndex r (p * k)) = 0 :=
    Finset.prod_eq_zero hmem hzero
  rwa [hprod, abs_zero, max_eq_left zero_le_one, mul_one] at hhi

/-- The volume function of the figure-eight knot is bounded below by a positive number on the
interval `|a - 1| ≤ 1/10`: it is a decreasing function of `|a - 1|`. -/
theorem exists_pos_le_figureEightVolume :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, |a - 1| ≤ 1 / 10 →
      c ≤ Hyperbolic.figureEightVolume (π * |a - 1|) := by
  have h11 : |(11 / 10 : ℝ) - 1| = 1 / 10 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  refine ⟨Hyperbolic.figureEightVolume (π * (1 / 10)), ?_, fun a ha => ?_⟩
  · have := figureEightVolume_pos_of_abs_sub_one_le (a := 11 / 10) h11.le
    rwa [h11] at this
  · have hpi := pi_pos
    obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
    have hc := Hyperbolic.FigureEightLongitude.continuous_log_norm
      (Z := Hyperbolic.figureEightVolume.longitude) fun _ => rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (π * |a - 1|))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (π * |a - 1|) (π * (1 / 10)))
    have hpos : 0 ≤ ∫ t in (π * |a - 1|)..(π * (1 / 10)),
        log ‖Hyperbolic.figureEightVolume.longitude t‖ := by
      rcases (show π * |a - 1| ≤ π * (1 / 10) by linarith).eq_or_lt with h | h
      · rw [h, intervalIntegral.integral_same]
      · exact (Hyperbolic.FigureEightLongitude.integral_log_norm_pos
          (Z := Hyperbolic.figureEightVolume.longitude) (fun _ => rfl) hy0 h (by linarith)).le
    rw [figureEightVolume_eq_sub_integral hy0 (by linarith),
      figureEightVolume_eq_sub_integral (by positivity) (by linarith)]
    linarith

/-- There is a rate `c > 0` such that every interval inside `|a - 1| ≤ 1/10` contains a number `a`
with `|S_N(a)| > exp (c N)` for all large `N`. -/
theorem exists_rate_figureEightSum :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ, 9 / 10 ≤ u → u < v → v ≤ 11 / 10 →
      ∃ a ∈ Set.Ioo u v, ∀ᶠ N : ℕ in atTop, exp (c * N) < |figureEightSum a N| := by
  obtain ⟨c, hc, hvol⟩ := exists_pos_le_figureEightVolume
  have hpi := pi_pos
  refine ⟨c / (4 * π), by positivity, fun u v hu huv hv => ?_⟩
  obtain ⟨a, ⟨hau, hav⟩, hirr, hlim⟩ :=
    exists_irrational_tendsto_log_abs_sub_round (by linarith : 0 < u) huv
  have ha : |a - 1| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have ha0 : 0 < a := by linarith
  have hL := hvol a ha
  rw [figureEightVolume_eq_lobachevsky_figureEightAngle ha] at hL
  obtain ⟨hne, hgrow⟩ := figureEightSum_growth ha (by linarith)
    (tendsto_log_abs_figureEightProd ha (Or.inr ⟨hirr, hlim⟩))
  refine ⟨a, ⟨hau, hav⟩, ?_⟩
  have hev := hgrow.eventually (lt_mem_nhds (show c / 3 < _ by linarith))
  filter_upwards [hev, hne, eventually_gt_atTop 0] with N hN hN1 hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  rw [← lt_log_iff_exp_lt (abs_pos.2 hN1)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hN'] at hN
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have h1 : c * N < 3 * (π * a) * log |figureEightSum a N| := by linarith
  have hlog : 0 < log |figureEightSum a N| := by
    by_contra h
    have : 3 * (π * a) * log |figureEightSum a N| ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    have h2 : 0 < c * N := by positivity
    linarith
  have h3 : 3 * (π * a) * log |figureEightSum a N| ≤ 4 * π * log |figureEightSum a N| := by
    refine mul_le_mul_of_nonneg_right ?_ hlog.le
    nlinarith
  linarith

/-- A set of real numbers that contains every `a` with `|a - 1| > 1/10` and meets every interval
inside `|a - 1| ≤ 1/10` is dense. -/
theorem dense_of_forall_interval {s : Set ℝ} (hs : ∀ a : ℝ, 1 / 10 < |a - 1| → a ∈ s)
    (h : ∀ u v : ℝ, 9 / 10 ≤ u → u < v → v ≤ 11 / 10 → (Set.Ioo u v ∩ s).Nonempty) : Dense s := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  rcases le_or_gt (11 / 10) x with h1 | h1
  · refine ⟨x + r / 2, ?_, hs _ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rcases le_or_gt x (9 / 10) with h2 | h2
  · refine ⟨x - r / 2, ?_, hs _ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
      linarith
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := h x (min (x + r) (11 / 10)) h2.le
      (lt_min (by linarith) h1) (min_le_right _ _)
    refine ⟨y, ?_, hy⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (x + r) (11 / 10)]

/-- **Two rates at one irrational number.**  There is a rate `c > 0` such that every neighbourhood
of `1` contains an irrational number `a` for which `|S_N(a)| > exp (c N)` for infinitely many `N`
and `|S_N(a)| < N + 1` for infinitely many `N`. -/
theorem exists_irrational_frequently_figureEightSum :
    ∃ c : ℝ, 0 < c ∧ ∀ U ∈ 𝓝 (1 : ℝ), ∃ a ∈ U, Irrational a ∧
      (∃ᶠ N : ℕ in atTop, exp (c * N) < |figureEightSum a N|) ∧
      ∃ᶠ N : ℕ in atTop, |figureEightSum a N| < N + 1 := by
  obtain ⟨c, hc, hrate⟩ := exists_rate_figureEightSum
  refine ⟨c, hc, fun U hU => ?_⟩
  have hfar : IsOpen {a : ℝ | 1 / 10 < |a - 1|} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  -- the numbers with a large value from the index `n` on
  let G : ℕ → Set ℝ := fun n =>
    {a | 1 / 10 < |a - 1|} ∪ ⋃ N ∈ Set.Ici n, {a | exp (c * N) < |figureEightSum a N|}
  have hGo : ∀ n, IsOpen (G n) := fun n => hfar.union <| isOpen_biUnion fun N _ =>
    isOpen_lt continuous_const (continuous_figureEightSum N).abs
  have hGd : ∀ n, Dense (G n) := fun n => by
    refine dense_of_forall_interval (fun a ha => Or.inl ha) fun u v hu huv hv => ?_
    obtain ⟨a, ha, hev⟩ := hrate u v hu huv hv
    obtain ⟨N, hN, hnN⟩ := (hev.and (eventually_ge_atTop n)).exists
    exact ⟨a, ha, Or.inr (Set.mem_biUnion hnN hN)⟩
  -- the numbers with a small value from the index `n` on
  let H : ℕ → Set ℝ := fun n =>
    {a | 1 / 10 < |a - 1|} ∪ ⋃ N ∈ Set.Ici n, {a | |figureEightSum a N| < N + 1}
  have hHo : ∀ n, IsOpen (H n) := fun n => hfar.union <| isOpen_biUnion fun N _ =>
    isOpen_lt (continuous_figureEightSum N).abs continuous_const
  have hHd : ∀ n, Dense (H n) := fun n => by
    refine dense_of_forall_interval (fun a ha => Or.inl ha) fun u v hu huv hv => ?_
    -- a rational number other than `1` in the interval
    obtain ⟨r, hr1, hr2, hr⟩ : ∃ r : ℚ, u < r ∧ (r : ℝ) < v ∧ r ≠ 1 := by
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn huv
      obtain ⟨r', h3, h4⟩ := exists_rat_btwn h2
      by_cases h : r = 1
      · refine ⟨r', h1.trans h3, h4, fun h' => ?_⟩
        rw [h, h'] at h3
        exact lt_irrefl _ h3
      · exact ⟨r, h1, h2, h⟩
    obtain ⟨N, hnN, -, hN⟩ := exists_abs_figureEightSum_le hr
      (abs_le.2 ⟨by linarith, by linarith⟩) n
    exact ⟨r, ⟨hr1, hr2⟩, Or.inr (Set.mem_biUnion hnN (hN.trans_lt (lt_add_one _)))⟩
  have hdense : Dense ((⋂ n, G n) ∩ (⋂ n, H n) ∩ {a | Irrational a}) :=
    Dense.inter_of_Gδ
      (IsGδ.inter (IsGδ.iInter_of_isOpen hGo) (IsGδ.iInter_of_isOpen hHo))
      IsGδ.setOfPred_irrational
      (Dense.inter_of_Gδ (IsGδ.iInter_of_isOpen hGo) (IsGδ.iInter_of_isOpen hHo)
        (dense_iInter_of_isOpen_nat hGo hGd) (dense_iInter_of_isOpen_nat hHo hHd))
      dense_irrational
  obtain ⟨a, ⟨⟨haG, haH⟩, hirr⟩, ha⟩ := hdense.inter_nhds_nonempty
    (inter_mem hU (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)))
  have hnear : ¬ 1 / 10 < |a - 1| := by
    have := ha.2
    rw [Metric.mem_ball, Real.dist_eq] at this
    exact not_lt.2 this.le
  refine ⟨a, ha.1, hirr, frequently_atTop.2 fun n => ?_, frequently_atTop.2 fun n => ?_⟩
  · obtain ⟨N, hN, h⟩ := Set.mem_iUnion₂.1 ((Set.mem_iInter.1 haG n).resolve_left hnear)
    exact ⟨N, hN, h⟩
  · obtain ⟨N, hN, h⟩ := Set.mem_iUnion₂.1 ((Set.mem_iInter.1 haH n).resolve_left hnear)
    exact ⟨N, hN, h⟩

/-- In every neighbourhood of `1` there is an irrational number `a` for which the sequence
`2πa / N · log |S_N(a)|` has no limit. -/
theorem exists_irrational_not_tendsto_figureEightSum {U : Set ℝ} (hU : U ∈ 𝓝 (1 : ℝ)) :
    ∃ a ∈ U, Irrational a ∧
      ¬ ∃ L : ℝ, Tendsto (fun N : ℕ => 2 * π * a / N * log |figureEightSum a N|) atTop (𝓝 L) := by
  obtain ⟨c, hc, h⟩ := exists_irrational_frequently_figureEightSum
  obtain ⟨a, ⟨haU, ha⟩, hirr, hlarge, hsmall⟩ := h (U ∩ Set.Ioi 0)
    (inter_mem hU (Ioi_mem_nhds one_pos))
  have ha0 : 0 < a := ha
  have hpi := pi_pos
  refine ⟨a, haU, hirr, ?_⟩
  rintro ⟨L, hL⟩
  have h1 : 2 * π * a * c ≤ L := by
    refine ge_of_tendsto_of_frequently hL ((hlarge.and_eventually (eventually_gt_atTop 0)).mono ?_)
    rintro N ⟨hN, hN0⟩
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have h2 := (lt_log_iff_exp_lt ((exp_pos _).trans hN)).2 hN
    rw [div_mul_eq_mul_div, le_div_iff₀ hN', mul_assoc]
    exact mul_le_mul_of_nonneg_left h2.le (by positivity)
  have h2 : L ≤ 0 := by
    have hlim : Tendsto (fun N : ℕ => 2 * π * a / N * log |figureEightSum a N| -
        2 * π * a * (log 2 / N + log (N : ℝ) / N)) atTop (𝓝 (L - 2 * π * a * (0 + 0))) :=
      hL.sub (((tendsto_const_div_atTop_nhds_zero_nat _).add
        tendsto_log_natCast_div_natCast).const_mul _)
    rw [add_zero, mul_zero, sub_zero] at hlim
    refine le_of_tendsto_of_frequently hlim
      ((hsmall.and_eventually (eventually_gt_atTop 0)).mono ?_)
    rintro N ⟨hN, hN0⟩
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hlog : log |figureEightSum a N| ≤ log 2 + log N := by
      rw [← log_mul two_ne_zero (by positivity)]
      rcases (abs_nonneg (figureEightSum a N)).eq_or_lt with h0 | h0
      · rw [← h0, log_zero]
        exact log_nonneg (by linarith)
      · exact log_le_log h0 (by linarith)
    have h3 : 2 * π * a / N * log |figureEightSum a N| -
        2 * π * a * (log 2 / N + log (N : ℝ) / N) =
        2 * π * a / N * (log |figureEightSum a N| - (log 2 + log N)) := by ring
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h3 : 0 < 2 * π * a * c := by positivity
  linarith

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
