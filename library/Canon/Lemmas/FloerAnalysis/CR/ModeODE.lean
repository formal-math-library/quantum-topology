/-
The first order equation `c' + κ c = g` on the line with a coefficient constant at both ends.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The equation of one mode

For a continuous `κ : ℝ → ℝ` equal to `a` near `-∞` and to `b` near `+∞`, with `a` and `b` non
zero, the equation `c' + κ c = g` with `g` compactly supported has an exponentially decaying
solution unless `b < 0 < a`; in that case the condition is `∫ g e^{∫κ} = 0`.  The homogeneous
equation has a non-zero bounded solution only for `a < 0 < b`.
-/

open Set MeasureTheory Filter intervalIntegral
open scoped Topology

noncomputable section

namespace FloerAnalysis

/-- The solution `exp (-∫₀ᵗ κ)` of `c' + κ c = 0` with value one at zero. -/
def modeExp (κ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-∫ x in (0 : ℝ)..t, κ x)

variable {κ : ℝ → ℝ} {a b T : ℝ}

/-- The coefficient is eventually the constant `a` on the left and `b` on the right. -/
structure HasEndValues (κ : ℝ → ℝ) (a b T : ℝ) : Prop where
  continuous : Continuous κ
  nonneg : 0 ≤ T
  left : ∀ t ≤ -T, κ t = a
  right : ∀ t, T ≤ t → κ t = b

/-- The opposite coefficient has the opposite end values. -/
lemma HasEndValues.neg (h : HasEndValues κ a b T) :
    HasEndValues (fun t => -κ t) (-a) (-b) T :=
  ⟨h.continuous.neg, h.nonneg, fun t ht => by simp [h.left t ht],
    fun t ht => by simp [h.right t ht]⟩

/-- A constant shift of the coefficient shifts the end values. -/
lemma HasEndValues.const_add (h : HasEndValues κ a b T) (c : ℝ) :
    HasEndValues (fun t => c + κ t) (c + a) (c + b) T :=
  ⟨continuous_const.add h.continuous, h.nonneg, fun t ht => by simp [h.left t ht],
    fun t ht => by simp [h.right t ht]⟩

/-- The exponential solution is positive. -/
lemma modeExp_pos (κ : ℝ → ℝ) (t : ℝ) : 0 < modeExp κ t := Real.exp_pos _

/-- The exponential solution starts at one. -/
@[simp]
lemma modeExp_zero (κ : ℝ → ℝ) : modeExp κ 0 = 1 := by simp [modeExp]

/-- Changing the sign of the coefficient inverts the exponential solution. -/
lemma modeExp_neg (κ : ℝ → ℝ) (t : ℝ) :
    modeExp (fun x => -κ x) t = (modeExp κ t)⁻¹ := by
  simp [modeExp, Real.exp_neg]

/-- The exponential solution solves `c' + κ c = 0`. -/
lemma hasDerivAt_modeExp (hκ : Continuous κ) (t : ℝ) :
    HasDerivAt (modeExp κ) (-κ t * modeExp κ t) t := by
  have h := ((hκ.integral_hasStrictDerivAt 0 t).hasDerivAt.neg).exp
  rwa [mul_comm] at h

/-- The exponential solution is continuous. -/
lemma continuous_modeExp (hκ : Continuous κ) : Continuous (modeExp κ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_modeExp hκ t).continuousAt

/-- The exponential solution is exponential on the right end. -/
lemma modeExp_of_ge (h : HasEndValues κ a b T) {t : ℝ} (ht : T ≤ t) :
    modeExp κ t = modeExp κ T * Real.exp (b * T) * Real.exp (-b * t) := by
  have e : ∫ x in T..t, κ x = (t - T) * b := by
    rw [integral_congr (g := fun _ => b)]
    · simp
    · intro x hx
      rw [uIcc_of_le ht] at hx
      exact h.right x hx.1
  simp only [modeExp, ← Real.exp_add]
  rw [← integral_add_adjacent_intervals (h.continuous.intervalIntegrable 0 T)
    (h.continuous.intervalIntegrable T t), e]
  ring_nf

/-- The exponential solution is exponential on the left end. -/
lemma modeExp_of_le (h : HasEndValues κ a b T) {t : ℝ} (ht : t ≤ -T) :
    modeExp κ t = modeExp κ (-T) * Real.exp (-a * T) * Real.exp (-a * t) := by
  have e : ∫ x in (-T)..t, κ x = (t + T) * a := by
    rw [integral_congr (g := fun _ => a)]
    · simp
    · intro x hx
      rw [uIcc_of_ge ht] at hx
      exact h.left x hx.2
  simp only [modeExp, ← Real.exp_add]
  rw [← integral_add_adjacent_intervals (h.continuous.intervalIntegrable 0 (-T))
    (h.continuous.intervalIntegrable (-T) t), e]
  ring_nf

/-- A continuous solution of the integrated homogeneous equation is a multiple of the exponential
solution. -/
theorem eq_const_mul_modeExp (hκ : Continuous κ) {c : ℝ → ℝ} (hc : Continuous c)
    (h : ∀ x y, c y - c x = -∫ t in x..y, κ t * c t) (t : ℝ) :
    c t = c 0 * modeExp κ t := by
  have hd : ∀ x, HasDerivAt c (-(κ x * c x)) x := fun x => by
    have h' := (((hκ.mul hc).integral_hasStrictDerivAt 0 x).hasDerivAt.neg).const_add (c 0)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have h0 := h 0 y
    simp only [Pi.neg_apply, Pi.mul_apply]
    linarith
  have hq : ∀ x, HasDerivAt (fun y => c y * modeExp (fun z => -κ z) y) 0 x := fun x => by
    have h' := (hd x).mul (hasDerivAt_modeExp (κ := fun z => -κ z) hκ.neg x)
    refine h'.congr_deriv ?_
    ring
  have h1 := is_const_of_deriv_eq_zero (fun x => (hq x).differentiableAt) (fun x => (hq x).deriv)
    t 0
  simp only [modeExp_zero, mul_one, modeExp_neg] at h1
  rw [← h1, mul_assoc, inv_mul_cancel₀ (modeExp_pos κ t).ne', mul_one]

/-- Unless `a < 0 < b`, the only bounded multiple of the exponential solution is zero. -/
theorem eq_zero_of_bounded (h : HasEndValues κ a b T) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬(a < 0 ∧ 0 < b)) {r C : ℝ} (hC : ∀ t, |r * modeExp κ t| ≤ C) : r = 0 := by
  by_contra hr
  have key : ∀ {l : Filter ℝ} [l.NeBot], Tendsto (modeExp κ) l atTop → False := fun hl => by
    obtain ⟨t, ht⟩ := (hl.eventually_gt_atTop (C / |r|)).exists
    have h' := hC t
    rw [abs_mul, abs_of_pos (modeExp_pos κ t)] at h'
    rw [div_lt_iff₀ (abs_pos.2 hr)] at ht
    linarith
  rcases hb.lt_or_gt with hb' | hb'
  · refine key (l := atTop) ?_
    have h1 : Tendsto (fun t => modeExp κ T * Real.exp (b * T) * Real.exp (-b * t)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.2 hb'))).const_mul_atTop
        (mul_pos (modeExp_pos κ T) (Real.exp_pos _))
    exact h1.congr' ((eventually_ge_atTop T).mono fun t ht => (modeExp_of_ge h ht).symm)
  · have ha' : 0 < a := lt_of_le_of_ne (not_lt.1 fun h0 => hab ⟨h0, hb'⟩) ha.symm
    refine key (l := atBot) ?_
    have h1 : Tendsto (fun t => modeExp κ (-T) * Real.exp (-a * T) * Real.exp (-a * t))
        atBot atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (neg_neg_iff_pos.2 ha')))
        |>.const_mul_atTop (mul_pos (modeExp_pos κ (-T)) (Real.exp_pos _))
    exact h1.congr' ((eventually_le_atBot (-T)).mono fun t ht => (modeExp_of_le h ht).symm)

/-- A continuous map, exponential near each end with exponents of decay or vanishing factors,
decays exponentially. -/
theorem exists_decay_of_ends {f : ℝ → ℝ} (hf : Continuous f) (ha : a ≠ 0) (hb : b ≠ 0)
    (hT : 0 ≤ T) {A B : ℝ} (hA : A = 0 ∨ a < 0) (hB : B = 0 ∨ 0 < b)
    (hleft : ∀ t ≤ -T, f t = A * Real.exp (-a * t))
    (hright : ∀ t, T ≤ t → f t = B * Real.exp (-b * t)) :
    ∃ δ > 0, ∃ C, ∀ t, |f t| ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (-T) T))
  set δ := min |a| |b|
  refine ⟨δ, lt_min (abs_pos.2 ha) (abs_pos.2 hb), |A| + |B| + |M| * Real.exp (δ * T),
    fun t => ?_⟩
  have hM0 : 0 ≤ |M| * Real.exp (δ * T) := mul_nonneg (abs_nonneg M) (Real.exp_pos _).le
  have mono : ∀ {x y C : ℝ}, |f t| ≤ x * y → x ≤ C → 0 ≤ y → |f t| ≤ C * y := fun h h' h'' =>
    h.trans (mul_le_mul_of_nonneg_right h' h'')
  rcases le_total t (-T) with h | h
  · refine mono (x := |A|) ?_ (by linarith [abs_nonneg B]) (Real.exp_pos _).le
    rw [hleft t h, abs_mul, Real.abs_exp]
    rcases hA with rfl | ha'
    · simp
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg A)
      have h1 : δ ≤ -a := (min_le_left _ _).trans_eq (abs_of_neg ha')
      rw [abs_of_nonpos (by linarith : t ≤ 0)]
      nlinarith
  rcases le_total T t with h' | h'
  · refine mono (x := |B|) ?_ (by linarith [abs_nonneg A]) (Real.exp_pos _).le
    rw [hright t h', abs_mul, Real.abs_exp]
    rcases hB with rfl | hb'
    · simp
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg B)
      have h1 : δ ≤ b := (min_le_right _ _).trans_eq (abs_of_pos hb')
      rw [abs_of_nonneg (by linarith : 0 ≤ t)]
      nlinarith
  · refine mono (x := |M| * Real.exp (δ * T)) ?_ (by linarith [abs_nonneg A, abs_nonneg B])
      (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add]
    refine ((hM t ⟨h, h'⟩).trans (le_abs_self M)).trans
      (le_mul_of_one_le_right (abs_nonneg M) (Real.one_le_exp ?_))
    have : |t| ≤ T := abs_le.2 ⟨h, h'⟩
    have : 0 ≤ δ := le_min (abs_nonneg a) (abs_nonneg b)
    nlinarith

/-- For `a < 0 < b` the exponential solution decays exponentially. -/
theorem exists_decay_modeExp (h : HasEndValues κ a b T) (ha : a < 0) (hb : 0 < b) :
    ∃ δ > 0, ∃ C, ∀ t, |modeExp κ t| ≤ C * Real.exp (-δ * |t|) :=
  exists_decay_of_ends (continuous_modeExp h.continuous) ha.ne hb.ne' h.nonneg (Or.inr ha)
    (Or.inr hb) (fun _ => modeExp_of_le h) (fun _ => modeExp_of_ge h)

/-- The inhomogeneous equation with compactly supported right hand side has an exponentially
decaying solution, under the condition `∫ g e^{∫κ} = 0` if `b < 0 < a`. -/
theorem exists_decaying_solution (h : HasEndValues κ a b T) (ha : a ≠ 0) (hb : b ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : ∀ t, T ≤ |t| → g t = 0)
    (hcond : b < 0 → 0 < a → ∫ t in (-T)..T, g t * modeExp (fun x => -κ x) t = 0) :
    ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (g t - κ t * c t) t) ∧
      ∃ δ > 0, ∃ C, ∀ t, |c t| ≤ C * Real.exp (-δ * |t|) := by
  set F : ℝ → ℝ := fun t => g t * modeExp (fun x => -κ x) t with hFdef
  have hF : Continuous F := hg.mul (continuous_modeExp (κ := fun x => -κ x) h.continuous.neg)
  have hright : ∀ t, T ≤ t → ∫ x in (0 : ℝ)..t, F x = ∫ x in (0 : ℝ)..T, F x := fun t ht => by
    rw [← integral_add_adjacent_intervals (hF.intervalIntegrable 0 T) (hF.intervalIntegrable T t),
      integral_congr (a := T) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le ht] at hx
      simp [hFdef, hsupp x (hx.1.trans (le_abs_self x))]
  have hleft : ∀ t ≤ -T, ∫ x in (0 : ℝ)..t, F x = ∫ x in (0 : ℝ)..(-T), F x := fun t ht => by
    rw [← integral_add_adjacent_intervals (hF.intervalIntegrable 0 (-T))
      (hF.intervalIntegrable (-T) t),
      integral_congr (a := -T) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_ge ht] at hx
      simp [hFdef, hsupp x ((le_neg.2 hx.2).trans (neg_le_abs x))]
  obtain ⟨K, hK₁, hK₂⟩ : ∃ K : ℝ, (K + ∫ x in (0 : ℝ)..(-T), F x = 0 ∨ a < 0) ∧
      (K + ∫ x in (0 : ℝ)..T, F x = 0 ∨ 0 < b) := by
    rcases ha.lt_or_gt with ha' | ha'
    · exact ⟨-∫ x in (0 : ℝ)..T, F x, Or.inr ha', Or.inl (neg_add_cancel _)⟩
    · refine ⟨-∫ x in (0 : ℝ)..(-T), F x, Or.inl (neg_add_cancel _), ?_⟩
      rcases hb.lt_or_gt with hb' | hb'
      · left
        rw [integral_symm (-T) 0, neg_neg,
          integral_add_adjacent_intervals (hF.intervalIntegrable (-T) 0)
            (hF.intervalIntegrable 0 T)]
        exact hcond hb' ha'
      · exact Or.inr hb'
  set c : ℝ → ℝ := fun t => modeExp κ t * (K + ∫ x in (0 : ℝ)..t, F x) with hcdef
  have hd : ∀ t, HasDerivAt c (g t - κ t * c t) t := fun t => by
    have h' := (hasDerivAt_modeExp h.continuous t).mul
      ((hF.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add K)
    refine h'.congr_deriv ?_
    have h1 : modeExp κ t * modeExp (fun x => -κ x) t = 1 := by
      rw [modeExp_neg, mul_inv_cancel₀ (modeExp_pos κ t).ne']
    simp only [hcdef, hFdef]
    linear_combination g t * h1
  refine ⟨c, hd, exists_decay_of_ends (a := a) (b := b) (T := T)
    (A := (K + ∫ x in (0 : ℝ)..(-T), F x) * (modeExp κ (-T) * Real.exp (-a * T)))
    (B := (K + ∫ x in (0 : ℝ)..T, F x) * (modeExp κ T * Real.exp (b * T)))
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) ha hb h.nonneg
    (hK₁.imp_left fun e => by rw [e, zero_mul]) (hK₂.imp_left fun e => by rw [e, zero_mul])
    (fun t ht => ?_) (fun t ht => ?_)⟩
  · simp only [hcdef]
    rw [hleft t ht, modeExp_of_le h ht]
    ring
  · simp only [hcdef]
    rw [hright t ht, modeExp_of_ge h ht]
    ring

end FloerAnalysis
