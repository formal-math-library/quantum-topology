/-
The one-variable functions of the model of three saddles in a strip.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The profiles of a strip with three saddles

Across the strip the speed is `ξ - c` near `ξ = c` for `c = -1, 0, 1` and `ξ` far away.  The lift
is zero there, pushes up about `ξ = -1/2` and down about `ξ = 1/2`.  With them the field
`(speed ξ, lift ξ - v)` has no zeros besides `(c, 0)`, and there is a function that increases
along it.

## Main definitions

* `Canon.Sutured.StripModel.speed`, `Canon.Sutured.StripModel.lift`
* `Canon.Sutured.StripModel.potential`

## Main results

* `Canon.Sutured.StripModel.exists_weight`
* `Canon.Sutured.StripModel.exists_crossing`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.Sutured.StripModel

/-- A bump that is one next to one and zero below a half. -/
private def shiftBump : ContDiffBump (1 : ℝ) := ⟨7 / 16, 1 / 2, by norm_num, by norm_num⟩

/-- The speed across the strip. -/
def speed (ξ : ℝ) : ℝ := ξ - shiftBump ξ + shiftBump (-ξ)

/-- The speed is smooth. -/
theorem contDiff_speed : ContDiff ℝ ∞ speed :=
  (contDiff_id.sub shiftBump.contDiff).add (shiftBump.contDiff.comp contDiff_neg)

private theorem shiftBump_eq_zero {ξ : ℝ} (h : 1 / 2 ≤ |ξ - 1|) : shiftBump ξ = 0 :=
  shiftBump.zero_of_le_dist (by rwa [Real.dist_eq])

private theorem shiftBump_eq_one {ξ : ℝ} (h : |ξ - 1| ≤ 7 / 16) : shiftBump ξ = 1 :=
  shiftBump.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])

/-- The speed is odd. -/
theorem speed_neg (ξ : ℝ) : speed (-ξ) = -speed ξ := by
  simp only [speed, neg_neg]
  ring

/-- In the middle the speed is `ξ`. -/
theorem speed_eq_self {ξ : ℝ} (h : |ξ| ≤ 1 / 2) : speed ξ = ξ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [speed, shiftBump_eq_zero (le_abs.2 (Or.inr (by linarith))),
    shiftBump_eq_zero (le_abs.2 (Or.inr (by linarith)))]
  ring

/-- Near one the speed is `ξ - 1`. -/
theorem speed_eq_sub {ξ : ℝ} (h : |ξ - 1| ≤ 7 / 16) : speed ξ = ξ - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [speed, shiftBump_eq_one h, shiftBump_eq_zero (le_abs.2 (Or.inr (by linarith)))]
  ring

/-- Far away the speed is `ξ`. -/
theorem speed_eq_far {ξ : ℝ} (h : 2 ≤ |ξ|) : speed ξ = ξ := by
  rw [speed, shiftBump_eq_zero, shiftBump_eq_zero] <;> [ring; skip; skip]
  all_goals rcases le_abs.1 h with h1 | h1
  all_goals first
    | exact le_abs.2 (Or.inr (by linarith))
    | exact le_abs.2 (Or.inl (by linarith))

/-- Besides `0` and `± 1` the speed vanishes only next to `± 1/2`. -/
theorem speed_eq_zero {ξ : ℝ} (h : speed ξ = 0) :
    ξ = 0 ∨ ξ = 1 ∨ ξ = -1 ∨ |(|ξ| - 1 / 2)| < 1 / 16 := by
  wlog hξ : 0 ≤ ξ generalizing ξ
  · rcases this (by rw [speed_neg, h, neg_zero]) (by linarith) with h' | h' | h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (by rwa [abs_neg] at h')))
  rw [abs_of_nonneg hξ]
  rcases le_or_gt ξ (1 / 2) with h1 | h1
  · exact Or.inl (by rw [speed_eq_self (by rwa [abs_of_nonneg hξ])] at h; exact h)
  rcases le_or_gt (|ξ - 1|) (7 / 16) with h2 | h2
  · exact Or.inr (Or.inl (by rw [speed_eq_sub h2] at h; linarith))
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [abs_lt]
  refine ⟨by linarith, not_le.1 fun h3 => ?_⟩
  have h4 : 23 / 16 < ξ := by
    rcases lt_abs.1 h2 with h4 | h4 <;> linarith
  rw [speed, shiftBump_eq_zero (ξ := -ξ) (le_abs.2 (Or.inr (by linarith)))] at h
  linarith [shiftBump.le_one (x := ξ)]

/-- A primitive of the speed. -/
def potential (ξ : ℝ) : ℝ := ∫ t in (0 : ℝ)..ξ, speed t

/-- The derivative of the potential is the speed. -/
theorem hasDerivAt_potential (ξ : ℝ) : HasDerivAt potential (speed ξ) ξ :=
  contDiff_speed.continuous.integral_hasStrictDerivAt 0 ξ |>.hasDerivAt

/-- The potential is smooth. -/
theorem contDiff_potential : ContDiff ℝ ∞ potential :=
  contDiff_infty_iff_deriv.2 ⟨fun ξ => (hasDerivAt_potential ξ).differentiableAt, by
    rw [show deriv potential = speed from funext fun ξ => (hasDerivAt_potential ξ).deriv]
    exact contDiff_speed⟩

/-- A smooth hump on `(-1/4, 1/4)`, at least one where `|t| ≤ 1/16`. -/
def hump (t : ℝ) : ℝ := expNegInvGlue (1 / 16 - t ^ 2) / expNegInvGlue (1 / 16 - 1 / 256)

/-- The hump is smooth. -/
theorem contDiff_hump : ContDiff ℝ ∞ hump :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _

/-- The hump is not negative. -/
theorem hump_nonneg (t : ℝ) : 0 ≤ hump t :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The hump is zero off `(-1/4, 1/4)`. -/
theorem hump_eq_zero {t : ℝ} (h : 1 / 4 ≤ |t|) : hump t = 0 := by
  rw [hump, expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs t]), zero_div]

/-- In the middle the hump is at least one. -/
theorem one_le_hump {t : ℝ} (h : |t| ≤ 1 / 16) : 1 ≤ hump t := by
  rw [hump, one_le_div (expNegInvGlue.pos_of_pos (by norm_num))]
  exact expNegInvGlue.monotone (by nlinarith [sq_abs t, abs_nonneg t])

/-- The push of size `M`: up next to `-1/2` and down next to `1/2`. -/
def lift (M ξ : ℝ) : ℝ := M * (hump (ξ + 1 / 2) - hump (ξ - 1 / 2))

/-- The push is smooth. -/
theorem contDiff_lift (M : ℝ) : ContDiff ℝ ∞ (lift M) :=
  contDiff_const.mul ((contDiff_hump.comp (contDiff_id.add contDiff_const)).sub
    (contDiff_hump.comp (contDiff_id.sub contDiff_const)))

/-- The push is odd. -/
theorem lift_neg (M ξ : ℝ) : lift M (-ξ) = -lift M ξ := by
  have e : ∀ t, hump (-t) = hump t := fun t => by simp [hump]
  rw [lift, lift, show -ξ + 1 / 2 = -(ξ - 1 / 2) by ring, show -ξ - 1 / 2 = -(ξ + 1 / 2) by ring,
    e, e]
  ring

/-- On the left the push is that of one hump. -/
theorem lift_left (M : ℝ) {ξ : ℝ} (h : ξ ≤ 1 / 4) : lift M ξ = M * hump (ξ + 1 / 2) := by
  rw [lift, hump_eq_zero (t := ξ - 1 / 2) (le_abs.2 (Or.inr (by linarith))), sub_zero]

/-- The push is zero except within a quarter of `± 1/2`. -/
theorem lift_eq_zero (M : ℝ) {ξ : ℝ} (h : 1 / 4 ≤ |(|ξ| - 1 / 2)|) : lift M ξ = 0 := by
  have key : ∀ c : ℝ, c = 1 / 2 ∨ c = -(1 / 2) → hump (ξ + c) = 0 := fun c hc => by
    refine hump_eq_zero ?_
    rcases le_total 0 ξ with h1 | h1
    · rw [abs_of_nonneg h1] at h
      rcases hc with rfl | rfl
      · exact le_abs.2 (Or.inl (by linarith))
      · rwa [← sub_eq_add_neg]
    · rw [abs_of_nonpos h1, show -ξ - 1 / 2 = -(ξ + 1 / 2) by ring, abs_neg] at h
      rcases hc with rfl | rfl
      · exact h
      · exact le_abs.2 (Or.inr (by linarith))
  rw [lift, key _ (Or.inl rfl), sub_eq_add_neg ξ, key _ (Or.inr rfl), sub_zero, mul_zero]

/-- Next to `± 1/2` the push is at least `M` in absolute value. -/
theorem le_abs_lift {M ξ : ℝ} (hM : 0 ≤ M) (h : |(|ξ| - 1 / 2)| ≤ 1 / 16) : M ≤ |lift M ξ| := by
  wlog hξ : ξ ≤ 0 generalizing ξ
  · have := this (ξ := -ξ) (by rwa [abs_neg]) (by linarith)
    rwa [lift_neg, abs_neg] at this
  rw [abs_of_nonpos hξ, show -ξ - 1 / 2 = -(ξ + 1 / 2) by ring, abs_neg] at h
  rw [lift_left M (by linarith), abs_of_nonneg (mul_nonneg hM (hump_nonneg _))]
  exact le_mul_of_one_le_right hM (one_le_hump h)

/-- With a great weight `A` on the potential, `A F(ξ) + lift(ξ) v - v²/2` increases along the
field `(speed ξ, lift ξ - v)` for `|v| ≤ V`, except at the three saddles. -/
theorem exists_weight {V : ℝ} (hV : 0 < V) :
    ∃ A : ℝ, ∀ ξ v : ℝ, |v| ≤ V → ¬((ξ = 0 ∨ ξ = 1 ∨ ξ = -1) ∧ v = 0) →
      0 < A * speed ξ ^ 2 + (lift (3 * V) ξ - v) ^ 2 +
        deriv (lift (3 * V)) ξ * v * speed ξ := by
  set M := 3 * V
  have hd : Continuous (deriv (lift M)) := (contDiff_lift M).continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  -- away from `± 1/2` the speed is bounded below where the push moves
  set T : Set ℝ := Icc (-1) 1 ∩ {ξ | 1 / 16 ≤ |(|ξ| - 1 / 2)| ∧ |(|ξ| - 1 / 2)| ≤ 1 / 4}
  have hq : Continuous fun x : ℝ => |(|x| - 1 / 2)| := by fun_prop
  have hT : IsCompact T := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const))
  obtain ⟨m, hm, hmT⟩ : ∃ m > 0, ∀ ξ ∈ T, m ≤ |speed ξ| := by
    refine hT.exists_forall_le' contDiff_speed.continuous.abs.continuousOn fun ξ hξ => ?_
    rw [abs_pos]
    intro h0
    rcases speed_eq_zero h0 with rfl | rfl | rfl | h1
    · norm_num [T] at hξ
    · norm_num [T] at hξ
    · norm_num [T] at hξ
    · exact not_le.2 h1 hξ.2.1
  set D' := |D| + 1
  set A := D' * V / m + D' ^ 2 + 1
  have hA : 0 < A := by positivity
  refine ⟨A, fun ξ v hv hne => ?_⟩
  set S := speed ξ
  set L := lift M ξ
  by_cases hfar : 1 / 4 < |(|ξ| - 1 / 2)|
  · -- the push is zero nearby
    have h0 : lift M =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const hq).mem_nhds hfar] with x hx
      using lift_eq_zero M hx.le
    rw [h0.deriv_eq, deriv_const, show L = 0 from h0.self_of_nhds, zero_mul, zero_mul, add_zero,
      zero_sub, neg_sq]
    by_contra! hle
    have hS : S = 0 := by
      have h1 : A * S ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v]) (by positivity)
      simpa [hA.ne'] using h1
    have hv0 : v = 0 := by
      rw [hS] at hle
      nlinarith [sq_nonneg v]
    rcases speed_eq_zero hS with h | h | h | h
    · exact hne ⟨Or.inl h, hv0⟩
    · exact hne ⟨Or.inr (Or.inl h), hv0⟩
    · exact hne ⟨Or.inr (Or.inr h), hv0⟩
    · linarith
  have hξI : ξ ∈ Icc (-1 : ℝ) 1 := by
    have := abs_le.1 (not_lt.1 hfar)
    rw [mem_Icc, ← abs_le]
    linarith
  have hcross : |deriv (lift M) ξ * v * S| ≤ D' * V * |S| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hv (abs_nonneg _) (by positivity))
      (abs_nonneg _)
    exact ((hD ξ hξI).trans (le_abs_self D)).trans (le_add_of_nonneg_right zero_le_one)
  have hlow := neg_abs_le (deriv (lift M) ξ * v * S)
  by_cases hin : |(|ξ| - 1 / 2)| < 1 / 16
  · have hL : 2 * V ≤ |L - v| := by
      have h1 := le_abs_lift (M := M) (by positivity) hin.le
      linarith [abs_sub_abs_le_abs_sub L v]
    have hsq : (2 * V) ^ 2 ≤ (L - v) ^ 2 := by
      rw [← sq_abs (L - v)]
      exact pow_le_pow_left₀ (by positivity) hL 2
    -- A S² - D' V |S| ≥ -(D' V)² / (4 A)
    have hA' : D' ^ 2 < A := by
      have : 0 ≤ D' * V / m := by positivity
      linarith
    have h3 : 0 < A * V ^ 2 - D' ^ 2 * V ^ 2 / 4 := by
      linarith [mul_lt_mul_of_pos_right hA' (pow_pos hV 2), mul_pos hA (pow_pos hV 2)]
    have h4 : 0 < 4 * A * (A * |S| ^ 2 - D' * V * |S| + (2 * V) ^ 2) := by
      rw [show 4 * A * (A * |S| ^ 2 - D' * V * |S| + (2 * V) ^ 2) =
        (2 * A * |S| - D' * V) ^ 2 + (16 * (A * V ^ 2) - D' ^ 2 * V ^ 2) by ring]
      linarith [sq_nonneg (2 * A * |S| - D' * V), mul_pos hA (pow_pos hV 2)]
    have h5 := (mul_pos_iff_of_pos_left (mul_pos four_pos hA)).1 h4
    rw [sq_abs] at h5
    linarith
  · have hS : m ≤ |S| := hmT ξ ⟨hξI, not_lt.1 hin, not_lt.1 hfar⟩
    have hAm : D' * V < A * m := by
      have h1 : D' * V / m * m = D' * V := div_mul_cancel₀ _ hm.ne'
      nlinarith [mul_pos (show (0 : ℝ) < D' ^ 2 + 1 by positivity) hm]
    have h2 : D' * V * |S| < A * speed ξ ^ 2 := by
      rw [← sq_abs (speed ξ)]
      have hS0 : 0 < |S| := hm.trans_le hS
      have h3 : A * m * |S| ≤ A * |S| ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hA.le) hS0.le
      exact (mul_lt_mul_of_pos_right hAm hS0).trans_le h3
    nlinarith [sq_nonneg (L - v)]

/-- Below its size the push is crossed exactly twice on the left, with non-zero slope. -/
theorem exists_crossing {M a : ℝ} (ha : 0 < a) (hM : a < M) :
    ∃ t ∈ Ioo (0 : ℝ) (1 / 4),
      (∀ ξ, a < lift M ξ ↔ ξ ∈ Ioo (-(1 / 2) - t) (-(1 / 2) + t)) ∧
      (∀ ξ, lift M ξ = a ↔ ξ = -(1 / 2) - t ∨ ξ = -(1 / 2) + t) ∧
      0 < deriv (lift M) (-(1 / 2) - t) ∧ deriv (lift M) (-(1 / 2) + t) < 0 := by
  have hM0 : 0 < M := ha.trans hM
  set K := expNegInvGlue (1 / 16 - 1 / 256) with hK_def
  have hK : 0 < K := expNegInvGlue.pos_of_pos (by norm_num)
  have hKe : K = exp (-(1 / 16 - 1 / 256 : ℝ)⁻¹) := by
    rw [hK_def, expNegInvGlue, if_neg (by norm_num)]
  set R := (-log (a * K / M))⁻¹ with hR_def
  have hlog : log (a * K / M) < -(1 / 16 - 1 / 256 : ℝ)⁻¹ := by
    calc log (a * K / M) < log K := log_lt_log (by positivity) (by
          rw [div_lt_iff₀ hM0]; nlinarith)
      _ = _ := by rw [hKe, log_exp]
  have hRpos : 0 < R := inv_pos.2 (by
    linarith [inv_pos.2 (show (0 : ℝ) < 1 / 16 - 1 / 256 by norm_num)])
  have hRlt : R < 1 / 16 - 1 / 256 := by
    rw [hR_def, inv_lt_comm₀ (by rw [← inv_pos]; exact hRpos) (by norm_num)]
    linarith
  set t := Real.sqrt (1 / 16 - R)
  have ht2 : t ^ 2 = 1 / 16 - R := Real.sq_sqrt (by linarith)
  have ht : t ∈ Ioo (0 : ℝ) (1 / 4) := by
    refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hval : M * hump t = a := by
    rw [hump, ← hK_def, ht2, show (1 : ℝ) / 16 - (1 / 16 - R) = R by ring, expNegInvGlue,
      if_neg hRpos.not_ge, hR_def, inv_inv, neg_neg, exp_log (by positivity)]
    field_simp
  have hlt : ∀ x, |x| < t → a < M * hump x := fun x hx => by
    rw [← hval, hump, hump, ← hK_def]
    refine mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hK).2 ?_) hM0
    have h1 : R < 1 / 16 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, ht.1]
    rw [ht2, show (1 : ℝ) / 16 - (1 / 16 - R) = R by ring, expNegInvGlue, expNegInvGlue,
      if_neg hRpos.not_ge, if_neg (by linarith), exp_lt_exp, neg_lt_neg_iff]
    exact (inv_lt_inv₀ (hRpos.trans h1) hRpos).2 h1
  have hgt : ∀ x, t < |x| → M * hump x < a := fun x hx => by
    rw [← hval, hump, hump, ← hK_def]
    refine mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hK).2 ?_) hM0
    have h1 : 1 / 16 - x ^ 2 < R := by nlinarith [sq_abs x, abs_nonneg x, ht.1]
    rw [ht2, show (1 : ℝ) / 16 - (1 / 16 - R) = R by ring]
    rcases le_or_gt (1 / 16 - x ^ 2) 0 with h2 | h2
    · rw [expNegInvGlue.zero_of_nonpos h2]
      exact expNegInvGlue.pos_of_pos hRpos
    · rw [expNegInvGlue, expNegInvGlue, if_neg h2.not_ge, if_neg hRpos.not_ge, exp_lt_exp,
        neg_lt_neg_iff]
      exact (inv_lt_inv₀ hRpos h2).2 h1
  have htri : ∀ x, a < M * hump x ↔ |x| < t := fun x => by
    refine ⟨fun h => ?_, hlt x⟩
    rcases lt_trichotomy |x| t with h1 | h1 | h1
    · exact h1
    · rw [← show hump x = hump t by simp only [hump, ← sq_abs x, h1]] at hval
      linarith
    · linarith [hgt x h1]
  have heq : ∀ x, M * hump x = a ↔ |x| = t := fun x => by
    refine ⟨fun h => ?_, fun h => by
      rw [show hump x = hump t by simp only [hump, ← sq_abs x, h], hval]⟩
    rcases lt_trichotomy |x| t with h1 | h1 | h1
    · linarith [hlt x h1]
    · exact h1
    · linarith [hgt x h1]
  have hleft : ∀ ξ, a ≤ lift M ξ → ξ ≤ 1 / 4 := fun ξ h => by
    by_contra! h1
    rw [lift, hump_eq_zero (t := ξ + 1 / 2) (le_abs.2 (Or.inl (by linarith)))] at h
    nlinarith [mul_nonneg hM0.le (hump_nonneg (ξ - 1 / 2))]
  refine ⟨t, ht, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [lift_left M (hleft ξ h.le), htri, abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  · rw [lift_left M (by linarith [h.2, ht.2]), htri, abs_lt]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [lift_left M (hleft ξ h.ge), heq, abs_eq ht.1.le] at h
    rcases h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [lift_left M (by rcases h with h | h <;> linarith [ht.1, ht.2]), heq, abs_eq ht.1.le]
    rcases h with rfl | rfl
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
  · -- the slopes
    have key : ∀ x : ℝ, |x| = t →
        HasDerivAt (lift M) (-(2 * x) * (a / R ^ 2)) (-(1 / 2) + x) := fun x hx => by
      have hx2 : 1 / 16 - x ^ 2 = R := by rw [← sq_abs, hx, ht2]; ring
      have h1 : HasDerivAt (fun y => 1 / 16 - (y + 1 / 2) ^ 2) (-(2 * x)) (-(1 / 2) + x) :=
        (((hasDerivAt_id _).add_const (1 / 2 : ℝ)).fun_pow 2 |>.const_sub (1 / 16)).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun y : ℝ => exp (-y⁻¹)) (exp (-R⁻¹) * (R ^ 2)⁻¹)
          (1 / 16 - (-(1 / 2) + x + 1 / 2) ^ 2) := by
        rw [show 1 / 16 - (-(1 / 2) + x + 1 / 2) ^ 2 = R by rw [← hx2]; ring]
        exact ((hasDerivAt_inv hRpos.ne').neg.exp).congr_deriv (by simp [mul_comm])
      have hev : lift M =ᶠ[𝓝 (-(1 / 2) + x)]
          fun y => M / K * exp (-(1 / 16 - (y + 1 / 2) ^ 2)⁻¹) := by
        have hlt' : -(1 / 2) + x < 1 / 4 := by
          linarith [le_abs_self x, ht.2]
        filter_upwards [Iio_mem_nhds hlt', (h1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (0 : ℝ) < 1 / 16 - (-(1 / 2) + x + 1 / 2) ^ 2 by
            rw [show -(1 / 2 : ℝ) + x + 1 / 2 = x by ring, hx2]; exact hRpos)))] with y hy hy'
        rw [lift_left M (le_of_lt hy), hump, ← hK_def, expNegInvGlue,
          if_neg (not_le.2 (show (0 : ℝ) < 1 / 16 - (y + 1 / 2) ^ 2 from hy'))]
        ring
      refine (((h2.comp (-(1 / 2) + x) h1).const_mul (M / K)).congr_of_eventuallyEq
          hev).congr_deriv ?_
      rw [← hval, hump, ← hK_def, ht2, show (1 : ℝ) / 16 - (1 / 16 - R) = R by ring,
        expNegInvGlue, if_neg hRpos.not_ge]
      ring
    rw [sub_eq_add_neg (-(1 / 2) : ℝ), (key (-t) (by rw [abs_neg, abs_of_pos ht.1])).deriv,
      (key t (abs_of_pos ht.1)).deriv]
    have : 0 < a / R ^ 2 := by positivity
    constructor <;> nlinarith [ht.1, mul_pos ht.1 this]

end Canon.Sutured.StripModel
