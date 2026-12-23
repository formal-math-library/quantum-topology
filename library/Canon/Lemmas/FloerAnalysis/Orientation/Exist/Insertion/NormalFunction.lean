/-
A function on the strip with one simple zero at a given point.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.SimpleZero
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The normal zero

With `z = q - p` and `r` a rise from zero to one in time, `r t = e^{2πt} / (1 + e^{2πt})` near
`t = 0`, the quotient of `1 - r - r e^{2πi (p₁ - s)}` by its value `1 - r - r e^{2πi p₁}` on the
edges has a simple zero at `p` and no other in the strip, is one on the edges and early, is
`e^{-2πis}` late, and its `∂̄` is a smooth multiple of it.

## Main definitions

* `FloerAnalysis.Orientation.zeroFunction`: the function.
* `FloerAnalysis.Orientation.zeroRate`: the multiplier.

## Main results

* `FloerAnalysis.Orientation.dbar_zeroFunction`: the equation.
* `FloerAnalysis.Orientation.contDiffOn_zeroRate`: the multiplier is smooth in both arguments.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

/-- The logistic function of slope `2π`. -/
def logistic (τ : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * τ) / (1 + Real.exp (2 * Real.pi * τ))

/-- A rise from zero to one in the time `[-2, 2]` that is logistic on `[-1, 1]`. -/
def rise (τ : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 - τ) * Real.smoothTransition (2 + τ)) *
      Real.smoothTransition (τ + 1 / 2) +
    Real.smoothTransition (2 - τ) * Real.smoothTransition (2 + τ) * logistic τ

/-- The unit `e^{2πiθ}`. -/
def angleExp (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

/-- The numerator. -/
def zeroNum (p q : ℝ × ℝ) : ℂ :=
  1 - rise (q.2 - p.2) - rise (q.2 - p.2) * angleExp (p.1 - q.1)

/-- The value of the numerator on the edges. -/
def zeroDen (p q : ℝ × ℝ) : ℂ :=
  1 - rise (q.2 - p.2) - rise (q.2 - p.2) * angleExp p.1

/-- The function with a simple zero at `p`. -/
def zeroFunction (p q : ℝ × ℝ) : ℂ :=
  zeroNum p q / zeroDen p q

/-- The quotient of its `∂̄` by it. -/
def zeroRate (p q : ℝ × ℝ) : ℂ :=
  -(2 * Real.pi * Complex.I) * rise (q.2 - p.2) +
      Complex.I * (-angleExp (p.1 - q.1) - 1) *
        ((deriv rise (q.2 - p.2) -
          2 * Real.pi * rise (q.2 - p.2) * (1 - rise (q.2 - p.2)) : ℝ) : ℂ) / zeroNum p q -
    Complex.I * deriv rise (q.2 - p.2) * (-angleExp p.1 - 1) / zeroDen p q

/-- The logistic function is smooth. -/
theorem contDiff_logistic : ContDiff ℝ ∞ logistic :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    fun τ => (show 0 < 1 + Real.exp (2 * Real.pi * τ) by positivity).ne'

/-- Its derivative. -/
theorem hasDerivAt_logistic (τ : ℝ) :
    HasDerivAt logistic (2 * Real.pi * logistic τ * (1 - logistic τ)) τ := by
  have h0 : (1 + Real.exp (2 * Real.pi * τ)) ≠ 0 :=
    (show 0 < 1 + Real.exp (2 * Real.pi * τ) by positivity).ne'
  have h : HasDerivAt (fun x => Real.exp (2 * Real.pi * x))
      (Real.exp (2 * Real.pi * τ) * (2 * Real.pi)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi)).exp
  refine (h.fun_div (h.const_add 1) h0).congr_deriv ?_
  simp only [logistic]
  field_simp

/-- The comparison with one half. -/
theorem logistic_lt_half_iff (τ : ℝ) :
    (logistic τ < 1 / 2 ↔ τ < 0) ∧ (1 / 2 < logistic τ ↔ 0 < τ) := by
  have h0 : 0 < 1 + Real.exp (2 * Real.pi * τ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [logistic, div_lt_iff₀ h0]
    constructor
    · intro h
      by_contra hτ
      nlinarith [Real.one_le_exp (show 0 ≤ 2 * Real.pi * τ by nlinarith [Real.pi_pos])]
    · intro h
      nlinarith [Real.exp_lt_one_iff.2 (show 2 * Real.pi * τ < 0 by nlinarith [Real.pi_pos])]
  · rw [logistic, lt_div_iff₀ h0]
    constructor
    · intro h
      by_contra hτ
      nlinarith [Real.exp_le_one_iff.2 (show 2 * Real.pi * τ ≤ 0 by nlinarith [Real.pi_pos])]
    · intro h
      nlinarith [Real.one_lt_exp_iff.2 (show 0 < 2 * Real.pi * τ by nlinarith [Real.pi_pos])]

/-- The rise is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  have hw : ContDiff ℝ ∞ fun τ : ℝ =>
      Real.smoothTransition (2 - τ) * Real.smoothTransition (2 + τ) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  exact ((contDiff_const.sub hw).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).add
      (hw.mul contDiff_logistic)

/-- The rise is zero early. -/
theorem rise_of_le {τ : ℝ} (h : τ ≤ -2) : rise τ = 0 := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (show 2 + τ ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show τ + 1 / 2 ≤ 0 by linarith)]
  ring

/-- The rise is one late. -/
theorem rise_of_ge {τ : ℝ} (h : 2 ≤ τ) : rise τ = 1 := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (show 2 - τ ≤ 0 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ τ + 1 / 2 by linarith)]
  ring

/-- The rise is logistic near zero. -/
theorem rise_of_abs_le {τ : ℝ} (h : |τ| ≤ 1) : rise τ = logistic τ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [rise, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - τ by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 + τ by linarith)]

/-- The rise is one half at zero only. -/
theorem rise_eq_half_iff (τ : ℝ) : rise τ = 1 / 2 ↔ τ = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hτ
    by_cases h1 : |τ| ≤ 1
    · rw [rise_of_abs_le h1] at h
      rcases lt_or_gt_of_ne hτ with hn | hn
      · exact ((logistic_lt_half_iff τ).1.2 hn).ne h
      · exact ((logistic_lt_half_iff τ).2.2 hn).ne' h
    · set w := Real.smoothTransition (2 - τ) * Real.smoothTransition (2 + τ) with hw
      have hw0 : 0 ≤ w :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hw1 : w ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      rw [rise, ← hw] at h
      have hL0 : 0 ≤ logistic τ := by unfold logistic; positivity
      have hL1 : logistic τ ≤ 1 := by
        unfold logistic
        rw [div_le_one (by positivity)]
        linarith
      rcases lt_or_gt_of_ne hτ with hn | hn
      · have := (logistic_lt_half_iff τ).1.2 hn
        rw [Real.smoothTransition.zero_of_nonpos
          (show τ + 1 / 2 ≤ 0 by rw [abs_of_neg hn] at h1; linarith)] at h
        nlinarith
      · have := (logistic_lt_half_iff τ).2.2 hn
        rw [Real.smoothTransition.one_of_one_le
          (show 1 ≤ τ + 1 / 2 by rw [abs_of_pos hn] at h1; linarith)] at h
        nlinarith
  · subst h
    rw [rise_of_abs_le (by simp), logistic]
    norm_num

/-- The derivative of the rise. -/
theorem deriv_rise_of_abs_lt {τ : ℝ} (h : |τ| < 1) :
    deriv rise τ = 2 * Real.pi * rise τ * (1 - rise τ) := by
  have he : rise =ᶠ[𝓝 τ] logistic := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with x hx
    exact rise_of_abs_le hx.le
  rw [he.deriv_eq, (hasDerivAt_logistic τ).deriv, rise_of_abs_le h.le]

/-- The derivative of the rise beyond the interval. -/
theorem deriv_rise_of_two_lt {τ : ℝ} (h : 2 < |τ|) : deriv rise τ = 0 := by
  rcases lt_abs.1 h with h | h
  · have he : rise =ᶠ[𝓝 τ] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx using rise_of_ge (mem_Ioi.1 hx).le
    rw [he.deriv_eq, deriv_const]
  · have he : rise =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show τ < -2 by linarith)] with x hx
        using rise_of_le (mem_Iio.1 hx).le
    rw [he.deriv_eq, deriv_const]

/-- The unit has norm one. -/
theorem norm_angleExp (θ : ℝ) : ‖angleExp θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The unit is one at integers only. -/
theorem angleExp_eq_one_iff (θ : ℝ) : angleExp θ = 1 ↔ ∃ n : ℤ, θ = n := by
  rw [angleExp, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Complex.im h
    simp at h'
    nlinarith [Real.pi_pos]
  · subst h
    push_cast
    ring

/-- Sums go to products. -/
theorem angleExp_sub (θ η : ℝ) : angleExp (θ - η) = angleExp θ * angleExp (-η) := by
  rw [angleExp, angleExp, angleExp, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The derivative of the unit. -/
theorem hasDerivAt_angleExp_sub (c x : ℝ) :
    HasDerivAt (fun y => angleExp (c - y))
      (-(2 * Real.pi * Complex.I) * angleExp (c - x)) x := by
  have h := ((((hasDerivAt_id x).const_sub c).const_mul (2 * Real.pi)).ofReal_comp.mul_const
    Complex.I).cexp
  refine h.congr_deriv ?_
  simp [angleExp]
  ring

/-- The unit is smooth. -/
theorem contDiff_angleExp : ContDiff ℝ ∞ angleExp :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- A value `1 - r - r e` with `e` of norm one vanishes for `r = 1/2` and `e = 1` only. -/
theorem eq_half_of_combination_eq_zero {r : ℝ} {e : ℂ} (he : ‖e‖ = 1)
    (h : (1 : ℂ) - r - r * e = 0) : r = 1 / 2 ∧ e = 1 := by
  have h1 : (r : ℂ) * e = ((1 - r : ℝ) : ℂ) := by
    push_cast
    linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, he, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at h2
  have hr : r = 1 / 2 := by
    rcases abs_eq_abs.1 h2 with h3 | h3 <;> linarith
  refine ⟨hr, ?_⟩
  subst hr
  push_cast at h
  linear_combination (-2 : ℂ) * h

variable {p q : ℝ × ℝ}

/-- The numerator vanishes at the time of `p` only. -/
theorem snd_eq_of_zeroNum_eq_zero (h : zeroNum p q = 0) : q.2 = p.2 :=
  sub_eq_zero.1 ((rise_eq_half_iff _).1 (eq_half_of_combination_eq_zero (norm_angleExp _) h).1)

/-- The numerator vanishes at `p` only in the strip. -/
theorem zeroNum_eq_zero_iff (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    zeroNum p q = 0 ↔ q = p := by
  refine ⟨fun h => Prod.ext ?_ (snd_eq_of_zeroNum_eq_zero h), fun h => ?_⟩
  · obtain ⟨n, hn⟩ := (angleExp_eq_one_iff _).1
      (eq_half_of_combination_eq_zero (norm_angleExp _) h).2
    have h1 : (n : ℝ) < 1 := by linarith [hp.2, hq.1]
    have h2 : (-1 : ℝ) < n := by linarith [hp.1, hq.2]
    obtain rfl : n = 0 := by
      have : n < 1 := by exact_mod_cast h1
      have : (-1 : ℤ) < n := by exact_mod_cast h2
      omega
    simp at hn
    linarith
  · subst h
    simp [zeroNum, (rise_eq_half_iff 0).2 rfl, (angleExp_eq_one_iff 0).2 ⟨0, by simp⟩]
    norm_num

/-- The denominator does not vanish. -/
theorem zeroDen_ne_zero (hp : p.1 ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) : zeroDen p q ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (angleExp_eq_one_iff _).1
    (eq_half_of_combination_eq_zero (norm_angleExp _) h).2
  have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hp.2])
  have h2 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [hp.1])
  omega

/-- The function vanishes at `p` only in the strip. -/
theorem zeroFunction_eq_zero_iff (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    zeroFunction p q = 0 ↔ q = p := by
  rw [zeroFunction, div_eq_zero_iff, zeroNum_eq_zero_iff hp hq]
  simp [zeroDen_ne_zero hp q]

/-- The function is one on the edges. -/
theorem zeroFunction_edge (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 = 0 ∨ q.1 = 1) :
    zeroFunction p q = 1 := by
  have h : zeroNum p q = zeroDen p q := by
    rw [zeroNum, zeroDen, angleExp_sub, (angleExp_eq_one_iff (-q.1)).2 ?_, mul_one]
    rcases hq with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  rw [zeroFunction, h, div_self (zeroDen_ne_zero hp q)]

/-- The function and the multiplier early. -/
theorem zeroFunction_of_lt (h : q.2 - p.2 < -2) :
    zeroFunction p q = 1 ∧ zeroRate p q = 0 := by
  have hd := deriv_rise_of_two_lt (τ := q.2 - p.2) (by
    rw [abs_of_neg (by linarith)]; linarith)
  simp [zeroFunction, zeroNum, zeroDen, zeroRate, rise_of_le h.le, hd]

/-- The function and the multiplier late. -/
theorem zeroFunction_of_gt (h : 2 < q.2 - p.2) :
    zeroFunction p q = angleExp (-q.1) ∧ zeroRate p q = -(2 * Real.pi * Complex.I) := by
  have hd := deriv_rise_of_two_lt (τ := q.2 - p.2) (by
    rw [abs_of_pos (by linarith)]; linarith)
  have hne : angleExp p.1 ≠ 0 := Complex.exp_ne_zero _
  simp [zeroFunction, zeroNum, zeroDen, zeroRate, rise_of_ge h.le, hd, angleExp_sub p.1 q.1, hne]

/-- The combination `1 - r - r e` is smooth where its arguments are. -/
theorem contDiff_combination {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {τ θ : X → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun x => (1 : ℂ) - rise (τ x) - rise (τ x) * angleExp (θ x) := by
  have hr : ContDiff ℝ ∞ fun x => (rise (τ x) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_rise.comp hτ)
  exact (contDiff_const.sub hr).sub (hr.mul (contDiff_angleExp.comp hθ))

/-- The numerator is smooth in both arguments. -/
theorem contDiff_zeroNum : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => zeroNum a.1 a.2 :=
  contDiff_combination (τ := fun a : (ℝ × ℝ) × ℝ × ℝ => a.2.2 - a.1.2)
    (θ := fun a => a.1.1 - a.2.1)
    ((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst))
    ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd))

/-- The denominator is smooth in both arguments. -/
theorem contDiff_zeroDen : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => zeroDen a.1 a.2 :=
  contDiff_combination (τ := fun a : (ℝ × ℝ) × ℝ × ℝ => a.2.2 - a.1.2) (θ := fun a => a.1.1)
    ((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst))
    (contDiff_fst.comp contDiff_fst)

/-- The function is smooth in both arguments. -/
theorem contDiffOn_zeroFunction : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ × ℝ => zeroFunction a.1 a.2)
    {a | a.1.1 ∈ Ioo (0 : ℝ) 1} := by
  simp only [zeroFunction, div_eq_mul_inv]
  exact contDiff_zeroNum.contDiffOn.mul
    (contDiff_zeroDen.contDiffOn.inv fun a ha => zeroDen_ne_zero ha a.2)

/-- The multiplier is smooth in both arguments. -/
theorem contDiffOn_zeroRate : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ × ℝ => zeroRate a.1 a.2)
    {a | a.1.1 ∈ Ioo (0 : ℝ) 1} := by
  have hτ : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => a.2.2 - a.1.2 :=
    (contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst)
  have hθ : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => a.1.1 - a.2.1 :=
    (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
  have hr : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => rise (a.2.2 - a.1.2) := contDiff_rise.comp hτ
  have hd : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => deriv rise (a.2.2 - a.1.2) :=
    ((contDiff_infty_iff_deriv.1 contDiff_rise).2).comp hτ
  refine ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp hr).contDiffOn).add ?_).sub ?_
  · intro a _
    by_cases hn : zeroNum a.1 a.2 = 0
    · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt (continuous_abs.comp hτ.continuous)
          continuous_const).mem_nhds (show |a.2.2 - a.1.2| < (1 : ℝ) by
            simp [snd_eq_of_zeroNum_eq_zero hn]))] with x hx
        simp [deriv_rise_of_abs_lt hx]
      · simp [hn]
    · simp only [div_eq_mul_inv]
      exact (((contDiff_const.mul ((contDiff_angleExp.comp hθ).neg.sub contDiff_const)).mul
        (Complex.ofRealCLM.contDiff.comp (hd.sub ((contDiff_const.mul hr).mul
          (contDiff_const.sub hr))))).contDiffAt.mul
            (contDiff_zeroNum.contDiffAt.inv hn)).contDiffWithinAt
  · simp only [div_eq_mul_inv]
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd)).mul
      ((contDiff_angleExp.comp (contDiff_fst.comp contDiff_fst)).neg.sub
        contDiff_const)).contDiffOn.mul
      (contDiff_zeroDen.contDiffOn.inv fun a ha => zeroDen_ne_zero ha a.2)

/-- For a fixed centre the function is smooth. -/
theorem contDiff_zeroFunction (hp : p.1 ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (zeroFunction p) :=
  contDiffOn_univ.1 (ContDiffOn.comp (g := fun a : (ℝ × ℝ) × ℝ × ℝ => zeroFunction a.1 a.2)
    (f := fun q : ℝ × ℝ => (p, q)) contDiffOn_zeroFunction
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => hp)

/-- The two partial derivatives. -/
theorem fderiv_zeroFunction (hp : p.1 ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) :
    fderiv ℝ (zeroFunction p) q (1, 0) =
        2 * Real.pi * Complex.I * rise (q.2 - p.2) * angleExp (p.1 - q.1) / zeroDen p q ∧
      fderiv ℝ (zeroFunction p) q (0, 1) =
        (deriv rise (q.2 - p.2) * (-1 - angleExp (p.1 - q.1)) * zeroDen p q -
          zeroNum p q * (deriv rise (q.2 - p.2) * (-1 - angleExp p.1))) / zeroDen p q ^ 2 := by
  obtain ⟨s, t⟩ := q
  have hd := ((contDiff_zeroFunction hp).differentiable (by simp) (s, t)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (f := fun x : ℝ => (x, t)) s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have h2 := hd.comp_hasDerivAt (f := fun y : ℝ => (s, y)) t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hr : HasDerivAt (fun y => (rise (y - p.2) : ℂ)) ((deriv rise (t - p.2) : ℝ) : ℂ) t := by
    have := ((contDiff_rise.differentiable (by simp) (t - p.2)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const p.2)).ofReal_comp
    simpa using this
  refine ⟨h1.unique ?_, h2.unique ?_⟩
  · have h := (((hasDerivAt_angleExp_sub p.1 s).const_mul (rise (t - p.2) : ℂ)).const_sub
      ((1 : ℂ) - rise (t - p.2))).div_const (zeroDen p (s, t))
    exact h.congr_deriv (by ring)
  · have hn := (hr.const_sub 1).fun_sub (hr.mul_const (angleExp (p.1 - s)))
    have hde := (hr.const_sub 1).fun_sub (hr.mul_const (angleExp p.1))
    refine (hn.fun_div hde (zeroDen_ne_zero hp (s, t))).congr_deriv ?_
    simp only [zeroNum, zeroDen]
    ring

/-- **The equation.** The `∂̄` of the function is the multiplier times it. -/
theorem dbar_zeroFunction (hp : p.1 ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) :
    dbar (zeroFunction p) q = zeroRate p q * zeroFunction p q := by
  obtain ⟨h1, h2⟩ := fderiv_zeroFunction hp q
  rw [dbar, h1, h2]
  have hd := zeroDen_ne_zero hp q
  set r := rise (q.2 - p.2) with hr
  set r' := deriv rise (q.2 - p.2) with hr'
  set E := angleExp (p.1 - q.1)
  set E₀ := angleExp p.1
  have hN : zeroNum p q = 1 - (r : ℂ) - r * E := rfl
  by_cases hn : zeroNum p q = 0
  · obtain ⟨e1, e2⟩ := eq_half_of_combination_eq_zero (norm_angleExp _) hn
    have hw : r' = Real.pi / 2 := by
      rw [hr', deriv_rise_of_abs_lt (by simp [snd_eq_of_zeroNum_eq_zero hn]), e1]
      ring
    have e1' : r = 1 / 2 := e1
    have e2' : E = 1 := e2
    rw [zeroFunction, hn, zero_div, mul_zero, hw, e1', e2']
    push_cast
    field_simp
    linear_combination (0 : ℂ) * Complex.I_mul_I
  · simp only [zeroFunction, zeroRate, ← hr, ← hr']
    field_simp
    rw [hN]
    push_cast
    ring

/-- The derivatives at the zero. -/
theorem fderiv_zeroFunction_self (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (zeroFunction p) p (1, 0) ≠ 0 ∧
      fderiv ℝ (zeroFunction p) p (0, 1) = Complex.I * fderiv ℝ (zeroFunction p) p (1, 0) := by
  have h0 : zeroFunction p p = 0 :=
    (zeroFunction_eq_zero_iff hp ⟨hp.1.le, hp.2.le⟩).2 rfl
  refine ⟨?_, ?_⟩
  · rw [(fderiv_zeroFunction hp p).1]
    refine div_ne_zero ?_ (zeroDen_ne_zero hp p)
    rw [sub_self, (rise_eq_half_iff 0).2 rfl]
    simp [angleExp, Real.pi_ne_zero]
  · have h := dbar_zeroFunction hp p
    rw [h0, mul_zero, dbar] at h
    linear_combination (-Complex.I) * h + fderiv ℝ (zeroFunction p) p (0, 1) * Complex.I_mul_I

end FloerAnalysis.Orientation
