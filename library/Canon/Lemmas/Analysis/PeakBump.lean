/-
A smooth bump on an interval with a non-degenerate peak at a prescribed point.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A bump with a prescribed peak

For `l < c < r` the function
`t ↦ exp (-(c - l)² / (t - l) - (r - c)² / (r - t))` on `(l, r)`, extended by zero, is smooth,
vanishes outside `(l, r)`, increases strictly on `[l, c]`, decreases strictly on `[c, r]` and has
a non-degenerate maximum at `c`.

## Main definitions

* `PeakBump.bump l c r`: the bump.

## Main statements

* `PeakBump.contDiff_bump`: it is smooth.
* `PeakBump.deriv_bump_pos`, `PeakBump.deriv_bump_neg`: the sign of its derivative on `(l, c)`
  and on `(c, r)`.
* `PeakBump.deriv_bump_peak`, `PeakBump.deriv_deriv_bump_peak`: at `c` the derivative vanishes
  and the second derivative is negative.
* `PeakBump.deriv_bump_of_notMem`, `PeakBump.deriv_deriv_bump_of_notMem`: both derivatives
  vanish outside `(l, r)`.
-/

open Set Filter Topology
open scoped ContDiff

namespace PeakBump

variable {l c r : ℝ}

/-- The bump with support `[l, r]` and peak at `c`: the function
`exp (-(c - l)² / (t - l) - (r - c)² / (r - t))` of `t` in `(l, r)`, extended by zero. -/
noncomputable def bump (l c r t : ℝ) : ℝ :=
  expNegInvGlue ((t - l) / (c - l) ^ 2) * expNegInvGlue ((r - t) / (r - c) ^ 2)

/-- The bump is smooth. -/
theorem contDiff_bump (l c r : ℝ) : ContDiff ℝ ∞ (bump l c r) :=
  (expNegInvGlue.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The bump takes no negative value. -/
theorem bump_nonneg (l c r t : ℝ) : 0 ≤ bump l c r t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The bump vanishes to the left of `l`. -/
theorem bump_of_le {t : ℝ} (ht : t ≤ l) : bump l c r t = 0 := by
  unfold bump
  rw [expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sq_nonneg _)), zero_mul]

/-- The bump vanishes to the right of `r`. -/
theorem bump_of_ge {t : ℝ} (ht : r ≤ t) : bump l c r t = 0 := by
  unfold bump
  rw [expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sq_nonneg _)), mul_zero]

/-- The bump vanishes outside `(l, r)`. -/
theorem bump_of_notMem {t : ℝ} (ht : t ∉ Ioo l r) : bump l c r t = 0 := by
  by_cases h : l < t
  · exact bump_of_ge (not_lt.1 fun h' => ht ⟨h, h'⟩)
  · exact bump_of_le (not_lt.1 h)

/-- The exponent of the bump on `(l, r)`. -/
noncomputable def exponent (l c r t : ℝ) : ℝ :=
  -((c - l) ^ 2 * (t - l)⁻¹) - (r - c) ^ 2 * (r - t)⁻¹

/-- The logarithmic derivative of the bump on `(l, r)`. -/
noncomputable def slope (l c r t : ℝ) : ℝ :=
  (c - l) ^ 2 * (t - l)⁻¹ ^ 2 - (r - c) ^ 2 * (r - t)⁻¹ ^ 2

/-- On `(l, r)` the bump is the exponential of its exponent. -/
theorem bump_eq_exp (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l r) :
    bump l c r t = Real.exp (exponent l c r t) := by
  have h1 : 0 < (t - l) / (c - l) ^ 2 := div_pos (sub_pos.2 ht.1) (pow_pos (sub_pos.2 hlc) 2)
  have h2 : 0 < (r - t) / (r - c) ^ 2 := div_pos (sub_pos.2 ht.2) (pow_pos (sub_pos.2 hcr) 2)
  unfold bump expNegInvGlue exponent
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2), ← Real.exp_add, inv_div, inv_div]
  refine congrArg Real.exp ?_
  ring

/-- The derivative of the exponent. -/
theorem hasDerivAt_exponent {t : ℝ} (ht : t ∈ Ioo l r) :
    HasDerivAt (exponent l c r) (slope l c r t) t := by
  have hu : HasDerivAt (fun s : ℝ => (s - l)⁻¹) (-(t - l)⁻¹ ^ 2) t := by
    have h := ((hasDerivAt_id' t).sub_const l).fun_inv (sub_pos.2 ht.1).ne'
    have e : -(t - l)⁻¹ ^ 2 = -1 / (t - l) ^ 2 := by rw [inv_pow, neg_div, one_div]
    rw [e]
    exact h
  have hw : HasDerivAt (fun s : ℝ => (r - s)⁻¹) ((r - t)⁻¹ ^ 2) t := by
    have h := ((hasDerivAt_id' t).const_sub r).fun_inv (sub_pos.2 ht.2).ne'
    have e : (r - t)⁻¹ ^ 2 = - -1 / (r - t) ^ 2 := by rw [inv_pow, neg_neg, one_div]
    rw [e]
    exact h
  have h := ((hu.const_mul ((c - l) ^ 2)).neg).sub (hw.const_mul ((r - c) ^ 2))
  have e : slope l c r t = -((c - l) ^ 2 * -(t - l)⁻¹ ^ 2) - (r - c) ^ 2 * (r - t)⁻¹ ^ 2 := by
    unfold slope
    ring
  rw [e]
  exact h

/-- The derivative of the logarithmic derivative. -/
theorem hasDerivAt_slope {t : ℝ} (ht : t ∈ Ioo l r) :
    HasDerivAt (slope l c r)
      (-(2 * (c - l) ^ 2 * (t - l)⁻¹ ^ 3) - 2 * (r - c) ^ 2 * (r - t)⁻¹ ^ 3) t := by
  have hu : HasDerivAt (fun s : ℝ => (s - l)⁻¹) (-(t - l)⁻¹ ^ 2) t := by
    have h := ((hasDerivAt_id' t).sub_const l).fun_inv (sub_pos.2 ht.1).ne'
    have e : -(t - l)⁻¹ ^ 2 = -1 / (t - l) ^ 2 := by rw [inv_pow, neg_div, one_div]
    rw [e]
    exact h
  have hw : HasDerivAt (fun s : ℝ => (r - s)⁻¹) ((r - t)⁻¹ ^ 2) t := by
    have h := ((hasDerivAt_id' t).const_sub r).fun_inv (sub_pos.2 ht.2).ne'
    have e : (r - t)⁻¹ ^ 2 = - -1 / (r - t) ^ 2 := by rw [inv_pow, neg_neg, one_div]
    rw [e]
    exact h
  have h := ((hu.fun_pow 2).const_mul ((c - l) ^ 2)).sub ((hw.fun_pow 2).const_mul ((r - c) ^ 2))
  have e : -(2 * (c - l) ^ 2 * (t - l)⁻¹ ^ 3) - 2 * (r - c) ^ 2 * (r - t)⁻¹ ^ 3 =
      (c - l) ^ 2 * (((2 : ℕ) : ℝ) * (t - l)⁻¹ ^ (2 - 1) * -(t - l)⁻¹ ^ 2) -
        (r - c) ^ 2 * (((2 : ℕ) : ℝ) * (r - t)⁻¹ ^ (2 - 1) * (r - t)⁻¹ ^ 2) := by
    generalize (t - l)⁻¹ = u
    generalize (r - t)⁻¹ = w
    norm_num
    ring
  rw [e]
  exact h

/-- On `(l, r)` the derivative of the bump is the bump times its logarithmic derivative. -/
theorem hasDerivAt_bump (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l r) :
    HasDerivAt (bump l c r) (bump l c r t * slope l c r t) t := by
  have h1 : HasDerivAt (fun s => Real.exp (exponent l c r s))
      (Real.exp (exponent l c r t) * slope l c r t) t := (hasDerivAt_exponent ht).exp
  rw [bump_eq_exp hlc hcr ht]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact bump_eq_exp hlc hcr hs

/-- On `(l, r)` the derivative of the bump is the bump times its logarithmic derivative. -/
theorem deriv_bump (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l r) :
    deriv (bump l c r) t = bump l c r t * slope l c r t :=
  (hasDerivAt_bump hlc hcr ht).deriv

/-- The bump is positive on `(l, r)`. -/
theorem bump_pos (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l r) : 0 < bump l c r t := by
  rw [bump_eq_exp hlc hcr ht]
  exact Real.exp_pos _

/-- The logarithmic derivative is positive on `(l, c)`. -/
theorem slope_pos (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l c) : 0 < slope l c r t := by
  have h1 : 0 < t - l := sub_pos.2 ht.1
  have h2 : 0 < r - t := sub_pos.2 (ht.2.trans_le hcr.le)
  have h3 : 0 < r - c := sub_pos.2 hcr
  have h4 : 0 < c - l := h1.trans_le (sub_le_sub ht.2.le le_rfl)
  have e1 : 1 < (c - l) ^ 2 * (t - l)⁻¹ ^ 2 := by
    rw [← mul_pow, one_lt_sq_iff₀ (mul_pos h4 (inv_pos.2 h1)).le, ← div_eq_mul_inv, one_lt_div h1]
    exact sub_lt_sub_right ht.2 _
  have e2 : (r - c) ^ 2 * (r - t)⁻¹ ^ 2 < 1 := by
    rw [← mul_pow, sq_lt_one_iff₀ (mul_pos h3 (inv_pos.2 h2)).le, ← div_eq_mul_inv, div_lt_one h2]
    linarith [ht.2]
  unfold slope
  exact sub_pos.2 (e2.le.trans_lt e1)

/-- The logarithmic derivative is negative on `(c, r)`. -/
theorem slope_neg (hlc : l < c) {t : ℝ} (ht : t ∈ Ioo c r) : slope l c r t < 0 := by
  have h1 : 0 < t - l := sub_pos.2 (hlc.le.trans_lt ht.1)
  have h2 : 0 < r - t := sub_pos.2 ht.2
  have h3 : 0 < c - l := sub_pos.2 hlc
  have h4 : 0 < r - c := h2.trans_le (sub_le_sub le_rfl ht.1.le)
  have e1 : (c - l) ^ 2 * (t - l)⁻¹ ^ 2 < 1 := by
    rw [← mul_pow, sq_lt_one_iff₀ (mul_pos h3 (inv_pos.2 h1)).le, ← div_eq_mul_inv, div_lt_one h1]
    linarith [ht.1]
  have e2 : 1 < (r - c) ^ 2 * (r - t)⁻¹ ^ 2 := by
    rw [← mul_pow, one_lt_sq_iff₀ (mul_pos h4 (inv_pos.2 h2)).le, ← div_eq_mul_inv, one_lt_div h2]
    linarith [ht.1]
  unfold slope
  linarith

/-- The logarithmic derivative vanishes at `c`. -/
theorem slope_peak (hlc : l < c) (hcr : c < r) : slope l c r c = 0 := by
  have h1 : c - l ≠ 0 := (sub_pos.2 hlc).ne'
  have h2 : r - c ≠ 0 := (sub_pos.2 hcr).ne'
  unfold slope
  field_simp
  ring

/-- The derivative of the bump is positive on `(l, c)`. -/
theorem deriv_bump_pos (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo l c) :
    0 < deriv (bump l c r) t := by
  have ht' : t ∈ Ioo l r := ⟨ht.1, ht.2.trans hcr⟩
  rw [deriv_bump hlc hcr ht']
  exact mul_pos (bump_pos hlc hcr ht') (slope_pos hcr ht)

/-- The derivative of the bump is negative on `(c, r)`. -/
theorem deriv_bump_neg (hlc : l < c) (hcr : c < r) {t : ℝ} (ht : t ∈ Ioo c r) :
    deriv (bump l c r) t < 0 := by
  have ht' : t ∈ Ioo l r := ⟨hlc.trans ht.1, ht.2⟩
  rw [deriv_bump hlc hcr ht']
  exact mul_neg_of_pos_of_neg (bump_pos hlc hcr ht') (slope_neg hlc ht)

/-- The derivative of the bump vanishes at its peak `c`. -/
theorem deriv_bump_peak (hlc : l < c) (hcr : c < r) : deriv (bump l c r) c = 0 := by
  rw [deriv_bump hlc hcr ⟨hlc, hcr⟩, slope_peak hlc hcr, mul_zero]

/-- The second derivative of the bump is negative at its peak `c`. -/
theorem deriv_deriv_bump_peak (hlc : l < c) (hcr : c < r) :
    deriv (deriv (bump l c r)) c < 0 := by
  have hc : c ∈ Ioo l r := ⟨hlc, hcr⟩
  have h1 : 0 < c - l := sub_pos.2 hlc
  have h2 : 0 < r - c := sub_pos.2 hcr
  have hd : HasDerivAt (fun s => bump l c r s * slope l c r s)
      (bump l c r c * slope l c r c * slope l c r c + bump l c r c *
        (-(2 * (c - l) ^ 2 * (c - l)⁻¹ ^ 3) - 2 * (r - c) ^ 2 * (r - c)⁻¹ ^ 3)) c :=
    (hasDerivAt_bump hlc hcr hc).fun_mul (hasDerivAt_slope hc)
  have he : deriv (bump l c r) =ᶠ[𝓝 c] fun s => bump l c r s * slope l c r s := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with s hs
    exact deriv_bump hlc hcr hs
  rw [he.deriv_eq, hd.deriv, slope_peak hlc hcr, mul_zero, zero_add]
  refine mul_neg_of_pos_of_neg (bump_pos hlc hcr hc) ?_
  have e1 : (c - l) ^ 2 * (c - l)⁻¹ ^ 3 = (c - l)⁻¹ := by
    field_simp
  have e2 : (r - c) ^ 2 * (r - c)⁻¹ ^ 3 = (r - c)⁻¹ := by
    field_simp
  have p1 : 0 < (c - l)⁻¹ := inv_pos.2 h1
  have p2 : 0 < (r - c)⁻¹ := inv_pos.2 h2
  nlinarith

/-- A smooth function that vanishes on a half-line `[a, ∞)` has a vanishing derivative there. -/
theorem deriv_eq_zero_of_forall_ge {f : ℝ → ℝ} (hf : Continuous (deriv f)) {a : ℝ}
    (h : ∀ t, a ≤ t → f t = 0) {t : ℝ} (ht : a ≤ t) : deriv f t = 0 := by
  have hopen : ∀ s, a < s → deriv f s = 0 := by
    intro s hs
    have he : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact h x (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  rcases ht.lt_or_eq with h1 | h1
  · exact hopen t h1
  · subst h1
    have hcl : a ∈ closure (Ioi a) := by rw [closure_Ioi]; exact self_mem_Ici
    have hsub : Ioi a ⊆ {s | deriv f s = 0} := fun s hs => hopen s hs
    exact (closure_minimal hsub (isClosed_eq hf continuous_const)) hcl

/-- A smooth function that vanishes on a half-line `(-∞, a]` has a vanishing derivative there. -/
theorem deriv_eq_zero_of_forall_le {f : ℝ → ℝ} (hf : Continuous (deriv f)) {a : ℝ}
    (h : ∀ t, t ≤ a → f t = 0) {t : ℝ} (ht : t ≤ a) : deriv f t = 0 := by
  have hopen : ∀ s, s < a → deriv f s = 0 := by
    intro s hs
    have he : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      exact h x (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  rcases ht.lt_or_eq with h1 | h1
  · exact hopen t h1
  · subst h1
    have hcl : t ∈ closure (Iio t) := by rw [closure_Iio]; exact self_mem_Iic
    have hsub : Iio t ⊆ {s | deriv f s = 0} := fun s hs => hopen s hs
    exact (closure_minimal hsub (isClosed_eq hf continuous_const)) hcl

/-- The derivative of the bump is continuous. -/
theorem continuous_deriv_bump (l c r : ℝ) : Continuous (deriv (bump l c r)) :=
  (contDiff_bump l c r).continuous_deriv (by simp)

/-- The second derivative of the bump is continuous. -/
theorem continuous_deriv_deriv_bump (l c r : ℝ) : Continuous (deriv (deriv (bump l c r))) := by
  have h : ContDiff ℝ ∞ (deriv (bump l c r)) :=
    ((contDiff_infty_iff_deriv).1 (contDiff_bump l c r)).2
  exact h.continuous_deriv (by simp)

/-- The derivative of the bump vanishes outside `(l, r)`. -/
theorem deriv_bump_of_notMem {t : ℝ} (ht : t ∉ Ioo l r) : deriv (bump l c r) t = 0 := by
  by_cases h : l < t
  · exact deriv_eq_zero_of_forall_ge (continuous_deriv_bump l c r) (fun s hs => bump_of_ge hs)
      (not_lt.1 fun h' => ht ⟨h, h'⟩)
  · exact deriv_eq_zero_of_forall_le (continuous_deriv_bump l c r) (fun s hs => bump_of_le hs)
      (not_lt.1 h)

/-- The second derivative of the bump vanishes outside `(l, r)`. -/
theorem deriv_deriv_bump_of_notMem {t : ℝ} (ht : t ∉ Ioo l r) :
    deriv (deriv (bump l c r)) t = 0 := by
  by_cases h : l < t
  · exact deriv_eq_zero_of_forall_ge (continuous_deriv_deriv_bump l c r)
      (fun s hs => deriv_bump_of_notMem fun h' => absurd h'.2 (not_lt.2 hs))
      (not_lt.1 fun h' => ht ⟨h, h'⟩)
  · exact deriv_eq_zero_of_forall_le (continuous_deriv_deriv_bump l c r)
      (fun s hs => deriv_bump_of_notMem fun h' => absurd h'.1 (not_lt.2 hs)) (not_lt.1 h)

/-! ### The periodic bump -/

/-- The `2π`-periodic bump: the value of the bump `bump l c r` at the translate of `t` by a
multiple of `2π` that lies in `[l, l + 2π)`.  For `r ≤ l + 2π` it is the sum of the translates
of the bump by the multiples of `2π`. -/
noncomputable def perBump (l c r t : ℝ) : ℝ := bump l c r (toIcoMod Real.two_pi_pos l t)

/-- The periodic bump has period `2π`. -/
theorem periodic_perBump (l c r : ℝ) : Function.Periodic (perBump l c r) (2 * Real.pi) :=
  fun t => by
    unfold perBump
    rw [toIcoMod_add_right]

/-- Near a point of `[l, l + 2π)` the periodic bump is the sum of the bump and its translate by
`2π` to the left. -/
theorem bump_toIcoMod (hr : r ≤ l + 2 * Real.pi) {y : ℝ}
    (hy : y ∈ Ioo (l - 2 * Real.pi) (l + 2 * Real.pi)) :
    bump l c r (toIcoMod Real.two_pi_pos l y) =
      bump l c r y + bump l c r (y + 2 * Real.pi) := by
  by_cases h : l ≤ y
  · rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨h, hy.2⟩,
      bump_of_ge (show r ≤ y + 2 * Real.pi from hr.trans (add_le_add h le_rfl)), add_zero]
  · rw [not_le] at h
    rw [← toIcoMod_add_right Real.two_pi_pos l y,
      (toIcoMod_eq_self Real.two_pi_pos).2
          ⟨sub_le_iff_le_add.1 hy.1.le, add_lt_add_of_lt_of_le h le_rfl⟩,
      bump_of_le h.le, zero_add]

/-- Near every point the periodic bump is a sum of two translates of the bump. -/
theorem perBump_eventuallyEq (hr : r ≤ l + 2 * Real.pi) (t : ℝ) :
    perBump l c r =ᶠ[𝓝 t] fun s =>
      bump l c r (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi)) +
        bump l c r (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi) + 2 * Real.pi) := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos l t
  rw [toIcoMod] at hmem
  have hopen : IsOpen {s : ℝ | s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi) ∈
      Ioo (l - 2 * Real.pi) (l + 2 * Real.pi)} :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const)
  have ht : t ∈ {s : ℝ | s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi) ∈
      Ioo (l - 2 * Real.pi) (l + 2 * Real.pi)} :=
    ⟨by linarith [hmem.1, Real.two_pi_pos], hmem.2⟩
  filter_upwards [hopen.mem_nhds ht] with s hs
  unfold perBump
  rw [← bump_toIcoMod hr hs, toIcoMod_sub_zsmul]

/-- The sum of two translates of the bump that the periodic bump agrees with near a point. -/
theorem hasDerivAt_translates (l c r a s : ℝ) :
    HasDerivAt (fun s => bump l c r (s - a) + bump l c r (s - a + 2 * Real.pi))
      (deriv (bump l c r) (s - a) + deriv (bump l c r) (s - a + 2 * Real.pi)) s := by
  have hd : Differentiable ℝ (bump l c r) := (contDiff_bump l c r).differentiable (by simp)
  have h1 : HasDerivAt (fun s => bump l c r (s - a)) (deriv (bump l c r) (s - a)) s := by
    have := (hd (s - a)).hasDerivAt.comp_sub_const s a
    simpa using this
  have h2 : HasDerivAt (fun s => bump l c r (s - a + 2 * Real.pi))
      (deriv (bump l c r) (s - a + 2 * Real.pi)) s := by
    have e : (fun s => bump l c r (s - a + 2 * Real.pi)) =
        fun s => bump l c r (s - (a - 2 * Real.pi)) := by
      funext x
      congr 1
      exact sub_add _ _ _
    rw [e, show s - a + 2 * Real.pi = s - (a - 2 * Real.pi) by ring]
    have := (hd (s - (a - 2 * Real.pi))).hasDerivAt.comp_sub_const s (a - 2 * Real.pi)
    simpa using this
  exact h1.add h2

/-- The second derivative of the sum of two translates of the bump. -/
theorem hasDerivAt_deriv_translates (l c r a s : ℝ) :
    HasDerivAt (fun s => deriv (bump l c r) (s - a) + deriv (bump l c r) (s - a + 2 * Real.pi))
      (deriv (deriv (bump l c r)) (s - a) + deriv (deriv (bump l c r)) (s - a + 2 * Real.pi))
      s := by
  have hc : ContDiff ℝ ∞ (deriv (bump l c r)) :=
    ((contDiff_infty_iff_deriv).1 (contDiff_bump l c r)).2
  have hd : Differentiable ℝ (deriv (bump l c r)) := hc.differentiable (by simp)
  have h1 : HasDerivAt (fun s => deriv (bump l c r) (s - a))
      (deriv (deriv (bump l c r)) (s - a)) s := by
    have := (hd (s - a)).hasDerivAt.comp_sub_const s a
    simpa using this
  have h2 : HasDerivAt (fun s => deriv (bump l c r) (s - a + 2 * Real.pi))
      (deriv (deriv (bump l c r)) (s - a + 2 * Real.pi)) s := by
    have e : (fun s => deriv (bump l c r) (s - a + 2 * Real.pi)) =
        fun s => deriv (bump l c r) (s - (a - 2 * Real.pi)) := by
      funext x
      congr 1
      exact sub_add _ _ _
    rw [e, show s - a + 2 * Real.pi = s - (a - 2 * Real.pi) by ring]
    have := (hd (s - (a - 2 * Real.pi))).hasDerivAt.comp_sub_const s (a - 2 * Real.pi)
    simpa using this
  exact h1.add h2

/-- The periodic bump is smooth. -/
theorem contDiff_perBump (hr : r ≤ l + 2 * Real.pi) : ContDiff ℝ ∞ (perBump l c r) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hq : ContDiff ℝ ∞ fun s =>
      bump l c r (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi)) +
        bump l c r (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi) + 2 * Real.pi) :=
    ((contDiff_bump l c r).comp (contDiff_id.sub contDiff_const)).add
      ((contDiff_bump l c r).comp ((contDiff_id.sub contDiff_const).add contDiff_const))
  exact hq.contDiffAt.congr_of_eventuallyEq (perBump_eventuallyEq hr t)

/-- The derivative of the periodic bump at `t` is the derivative of the bump at the translate of
`t` in `[l, l + 2π)`. -/
theorem deriv_perBump (hr : r ≤ l + 2 * Real.pi) (t : ℝ) :
    deriv (perBump l c r) t = deriv (bump l c r) (toIcoMod Real.two_pi_pos l t) := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos l t
  rw [(perBump_eventuallyEq hr t).deriv_eq, (hasDerivAt_translates l c r _ t).deriv,
    ← toIcoMod, deriv_bump_of_notMem (t := toIcoMod Real.two_pi_pos l t + 2 * Real.pi)
      (fun h => h.2.not_ge (hr.trans (add_le_add hmem.1 le_rfl))), add_zero]

/-- The second derivative of the periodic bump at `t` is the second derivative of the bump at
the translate of `t` in `[l, l + 2π)`. -/
theorem deriv_deriv_perBump (hr : r ≤ l + 2 * Real.pi) (t : ℝ) :
    deriv (deriv (perBump l c r)) t =
      deriv (deriv (bump l c r)) (toIcoMod Real.two_pi_pos l t) := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos l t
  have he : deriv (perBump l c r) =ᶠ[𝓝 t] fun s =>
      deriv (bump l c r) (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi)) +
        deriv (bump l c r) (s - toIcoDiv Real.two_pi_pos l t • (2 * Real.pi) + 2 * Real.pi) := by
    refine (perBump_eventuallyEq hr t).deriv.trans (Filter.Eventually.of_forall fun s => ?_)
    exact (hasDerivAt_translates l c r _ s).deriv
  rw [he.deriv_eq, (hasDerivAt_deriv_translates l c r _ t).deriv, ← toIcoMod,
    deriv_deriv_bump_of_notMem (t := toIcoMod Real.two_pi_pos l t + 2 * Real.pi)
      (fun h => h.2.not_ge (hr.trans (add_le_add hmem.1 le_rfl))), add_zero]

/-- A translate of `t` by a multiple of `2π` that lies in `[l, l + 2π)` is the one that the
periodic bump is evaluated at. -/
theorem toIcoMod_eq_of_mem {t : ℝ} {k : ℤ} (h : t - k * (2 * Real.pi) ∈ Ico l (l + 2 * Real.pi)) :
    toIcoMod Real.two_pi_pos l t = t - k * (2 * Real.pi) :=
  (toIcoMod_eq_iff Real.two_pi_pos).2 ⟨h, k, by rw [zsmul_eq_mul]; ring⟩

/-- The translate of `t` in `[l, l + 2π)` differs from `t` by a multiple of `2π`. -/
theorem exists_toIcoMod_eq (l t : ℝ) :
    ∃ k : ℤ, toIcoMod Real.two_pi_pos l t = t - k * (2 * Real.pi) :=
  ⟨toIcoDiv Real.two_pi_pos l t, by rw [toIcoMod, zsmul_eq_mul]⟩

/-- The derivative of the periodic bump is positive at the points with a translate in
`(l, c)`. -/
theorem deriv_perBump_pos (hlc : l < c) (hcr : c < r) (hr : r ≤ l + 2 * Real.pi) {t : ℝ} {k : ℤ}
    (hk : t - k * (2 * Real.pi) ∈ Ioo l c) : 0 < deriv (perBump l c r) t := by
  rw [deriv_perBump hr, toIcoMod_eq_of_mem ⟨hk.1.le, hk.2.trans_le (hcr.le.trans hr)⟩]
  exact deriv_bump_pos hlc hcr hk

/-- The derivative of the periodic bump is negative at the points with a translate in
`(c, r)`. -/
theorem deriv_perBump_neg (hlc : l < c) (hcr : c < r) (hr : r ≤ l + 2 * Real.pi) {t : ℝ} {k : ℤ}
    (hk : t - k * (2 * Real.pi) ∈ Ioo c r) : deriv (perBump l c r) t < 0 := by
  rw [deriv_perBump hr, toIcoMod_eq_of_mem ⟨hlc.le.trans hk.1.le, hk.2.trans_le hr⟩]
  exact deriv_bump_neg hlc hcr hk

/-- The second derivative of the periodic bump is negative at the translates of the peak. -/
theorem deriv_deriv_perBump_neg (hlc : l < c) (hcr : c < r) (hr : r ≤ l + 2 * Real.pi) {t : ℝ}
    {k : ℤ} (hk : t - k * (2 * Real.pi) = c) : deriv (deriv (perBump l c r)) t < 0 := by
  rw [deriv_deriv_perBump hr, toIcoMod_eq_of_mem (by rw [hk]; exact ⟨hlc.le, by linarith⟩), hk]
  exact deriv_deriv_bump_peak hlc hcr

/-- The derivatives of the periodic bump at `t`, by the position of the translate of `t` in
`[l, l + 2π)`: the derivative is positive when the translate lies in `(l, c)` and negative when
it lies in `(c, r)`; at the peak `c` the derivative vanishes and the second derivative is
negative; elsewhere both vanish. -/
theorem perBump_cases (hlc : l < c) (hcr : c < r) (hr : r ≤ l + 2 * Real.pi) (t : ℝ) :
    ∃ k : ℤ,
      (t - k * (2 * Real.pi) ∈ Ioo l c ∧ 0 < deriv (perBump l c r) t) ∨
      (t - k * (2 * Real.pi) ∈ Ioo c r ∧ deriv (perBump l c r) t < 0) ∨
      (t - k * (2 * Real.pi) = c ∧ deriv (perBump l c r) t = 0 ∧
        deriv (deriv (perBump l c r)) t < 0) ∨
      (deriv (perBump l c r) t = 0 ∧ deriv (deriv (perBump l c r)) t = 0) := by
  obtain ⟨k, hk⟩ := exists_toIcoMod_eq l t
  refine ⟨k, ?_⟩
  rw [deriv_perBump hr, deriv_deriv_perBump hr, ← hk]
  by_cases hu : toIcoMod Real.two_pi_pos l t ∈ Ioo l r
  · rcases lt_trichotomy (toIcoMod Real.two_pi_pos l t) c with h | h | h
    · exact Or.inl ⟨⟨hu.1, h⟩, deriv_bump_pos hlc hcr ⟨hu.1, h⟩⟩
    · rw [h]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, deriv_bump_peak hlc hcr,
        deriv_deriv_bump_peak hlc hcr⟩))
    · exact Or.inr (Or.inl ⟨⟨h, hu.2⟩, deriv_bump_neg hlc hcr ⟨h, hu.2⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨deriv_bump_of_notMem hu, deriv_deriv_bump_of_notMem hu⟩))

end PeakBump
