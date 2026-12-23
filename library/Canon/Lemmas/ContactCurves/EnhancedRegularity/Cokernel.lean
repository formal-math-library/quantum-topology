/-
An obstruction for the equation of a coordinate along the branched disc.
-/
import Canon.Lemmas.ContactCurves.EnhancedRegularity.BranchedStrip
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The cokernel on the half plane with two punctures

The coordinate out of the plane of the ellipse along the branched disc is a bounded solution of
`∂u/∂x + i ∂u/∂y = f` whose values lie on `ℝ (2 + i)`, `i ℝ` and `ℝ (2 - i)` on the three
boundary arcs.  The holomorphic function `dualSolution`, a constant times a power of
`(z - 1) (z + 1)` with exponent in `(-1, -1/2)`, turns those lines to the reals and decays faster
than `1 / ‖z‖`, so the real part of its pairing with `f` has integral zero.

## Main statements

* `ContactCurves.EnhancedRegularity.not_exists_bounded_solution`.
-/

noncomputable section

namespace ContactCurves.EnhancedRegularity

open KnotContact MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate Interval
open Complex (I)

/-- The exponent. -/
def dualExponent : ℝ :=
  -(1 / 2) - Real.arctan (1 / 2) / Real.pi

theorem dualExponent_mem : -1 < dualExponent ∧ dualExponent < -(1 / 2) := by
  have h1 := Real.arctan_pos.2 (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : Real.arctan (1 / 2) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (1 / 2)]
  constructor <;> simp only [dualExponent] <;> linarith [div_pos h1 Real.pi_pos]

/-- The function orthogonal to the image. -/
def dualSolution (z : ℂ) : ℂ :=
  (-2 - I) * Complex.exp (dualExponent * logPair z)

theorem dualSolution_ne_zero (z : ℂ) : dualSolution z ≠ 0 :=
  mul_ne_zero (by simp [Complex.ext_iff]) (Complex.exp_ne_zero _)

theorem norm_dualSolution {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    ‖dualSolution z‖ ≤ 3 * (‖z - 1‖ ^ dualExponent * ‖z + 1‖ ^ dualExponent) := by
  have p1 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have p2 : 0 < ‖z + 1‖ := norm_pos_iff.2 (by rwa [← sub_neg_eq_add, sub_ne_zero])
  rw [dualSolution, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, logPair, Complex.add_re,
    halfLog_re, halfLog_re, mul_add, Real.exp_add, Real.rpow_def_of_pos p1,
    Real.rpow_def_of_pos p2, mul_comm dualExponent, mul_comm dualExponent]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ‖(-2 - I : ℂ)‖ ≤ ‖(-2 : ℂ)‖ + ‖I‖ := norm_sub_le _ _
    _ = 3 := by simp; norm_num

/-- Half a turn of the power is this unit number. -/
theorem exp_turn : Complex.exp (dualExponent * (Real.pi * I)) =
    (((√5)⁻¹ : ℝ) : ℂ) * (-1 - 2 * I) := by
  have h5 : √(1 + (1 / 2 : ℝ) ^ 2) = √5 / 2 := by
    rw [show 1 + (1 / 2 : ℝ) ^ 2 = 5 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e : dualExponent * Real.pi = -(Real.pi / 2 + Real.arctan (1 / 2)) := by
    rw [dualExponent]
    field_simp
    ring
  rw [show (dualExponent : ℂ) * (Real.pi * I) = ((dualExponent * Real.pi : ℝ) : ℂ) * I by
    push_cast; ring, e]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.sin_arctan, h5]
    simp
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_arctan, h5]
    simp
    field_simp
    rw [Real.sq_sqrt (by norm_num)]

/-- On every boundary arc it turns the line of the boundary condition to the reals. -/
theorem dualSolution_boundary {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) :
    (dualSolution s * if 1 < s then 2 - I else if -1 < s then I else 2 + I).im = 0 := by
  set m : ℂ := ((Real.exp (dualExponent * (logPair s).re) : ℝ) : ℂ) with hm
  have him := logPair_im_real h1 h2
  have e : dualSolution s =
      (-2 - I) * (m * Complex.exp (dualExponent * ((logPair s).im * I))) := by
    rw [dualSolution, hm, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    conv_lhs => rw [← Complex.re_add_im (logPair s)]
    push_cast
    ring
  have hm0 : m.im = 0 := Complex.ofReal_im _
  clear_value m
  rw [e, him]
  split_ifs with a b
  · simp [hm0]
    ring
  · rw [exp_turn]
    simp [hm0]
    ring
  · have : (dualExponent : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) =
        dualExponent * (Real.pi * I) + dualExponent * (Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_add, exp_turn]
    simp [hm0]
    ring

theorem differentiableAt_dualSolution {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    DifferentiableAt ℂ dualSolution z :=
  ((((hasDerivAt_logPair hz h1 h2).differentiableAt).const_mul _).cexp).const_mul _

/-- The weight: a bump about `i`. -/
def bump (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖z - I‖ ^ 2)

theorem bump_nonneg (z : ℂ) : 0 ≤ bump z := Real.smoothTransition.nonneg _

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

theorem bump_eq_zero {z : ℂ} (h : 3 / 4 ≤ ‖z - I‖) : bump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The right-hand side that is not attained. -/
def target (z : ℂ) : ℂ :=
  bump z • conj (dualSolution z)

theorem re_dualSolution_mul_target (z : ℂ) :
    (dualSolution z * target z).re = bump z * ‖dualSolution z‖ ^ 2 := by
  rw [target, Complex.real_smul, ← mul_assoc, mul_comm (dualSolution z), mul_assoc,
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem norm_dualSolution_far {z : ℂ} {R : ℝ} (hR : 1 < R) (hz : R ≤ ‖z‖) :
    ‖dualSolution z‖ ≤ 3 * (R - 1) ^ (2 * dualExponent) := by
  have hne : ∀ c : ℂ, ‖c‖ = 1 → z ≠ c := fun c hc e => by rw [e, hc] at hz; linarith
  have hb : ∀ c : ℂ, ‖c‖ = 1 → ‖z - c‖ ^ dualExponent ≤ (R - 1) ^ dualExponent := fun c hc =>
    Real.rpow_le_rpow_of_nonpos (by linarith)
      (by linarith [norm_sub_norm_le z c])
      (by linarith [dualExponent_mem.2])
  refine (norm_dualSolution (hne 1 (by simp)) (hne (-1) (by simp))).trans ?_
  rw [two_mul, Real.rpow_add (by linarith)]
  have h1 := hb 1 (by simp)
  have h2 : ‖z + 1‖ ^ dualExponent ≤ (R - 1) ^ dualExponent := by simpa using hb (-1) (by simp)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (by linarith) _)) (by norm_num)

/-- Near the real line the two factors are below a sum of two integrable singularities. -/
theorem norm_dualSolution_near {z : ℂ} (h1 : z.re ≠ 1) (h2 : z.re ≠ -1) :
    ‖dualSolution z‖ ≤ 3 * (|z.re - 1| ^ dualExponent + |z.re + 1| ^ dualExponent) := by
  have n1 : z ≠ 1 := fun e => h1 (by simp [e])
  have n2 : z ≠ -1 := fun e => h2 (by simp [e])
  refine (norm_dualSolution n1 n2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he : dualExponent ≤ 0 := by linarith [dualExponent_mem.2]
  have a1 : ‖z - 1‖ ^ dualExponent ≤ |z.re - 1| ^ dualExponent :=
    Real.rpow_le_rpow_of_nonpos (abs_pos.2 (sub_ne_zero.2 h1))
      (by simpa using Complex.abs_re_le_norm (z - 1)) he
  have a2 : ‖z + 1‖ ^ dualExponent ≤ |z.re + 1| ^ dualExponent :=
    Real.rpow_le_rpow_of_nonpos (abs_pos.2 (by rwa [← sub_neg_eq_add, sub_ne_zero]))
      (by simpa using Complex.abs_re_le_norm (z + 1)) he
  have p1 : 0 ≤ |z.re - 1| ^ dualExponent := by positivity
  have p2 : 0 ≤ |z.re + 1| ^ dualExponent := by positivity
  rcases le_or_gt 0 z.re with h | h
  · have : ‖z + 1‖ ^ dualExponent ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (le_trans (le_trans (by simp; linarith) (le_abs_self _)) (Complex.abs_re_le_norm _)) he
    nlinarith [Real.rpow_nonneg (norm_nonneg (z - 1)) dualExponent]
  · have : ‖z - 1‖ ^ dualExponent ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by simp; linarith)
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _))) he
    nlinarith [Real.rpow_nonneg (norm_nonneg (z + 1)) dualExponent]

theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ r) volume a b := by
  have pos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := fun c hc =>
    (intervalIntegral.intervalIntegrable_rpow' hr).congr fun x hx => by
      rw [uIoc_of_le hc] at hx
      simp [abs_of_pos hx.1]
  have all : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := fun c => by
    rcases le_total 0 c with hc | hc
    · exact pos c hc
    · have := (pos (-c) (by linarith))
      rw [IntervalIntegrable.iff_comp_neg] at this
      simpa using this
  exact (all a).symm.trans (all b)

/-- There is no bounded solution. -/
theorem not_exists_bounded_solution (u : ℂ → ℂ) (u' : ℂ → ℂ →L[ℝ] ℂ) {M : ℝ}
    (hc : ∀ s : ℝ, s ≠ 1 → s ≠ -1 → ContinuousWithinAt u upperHalf s)
    (hd : ∀ z : ℂ, 0 < z.im → HasFDerivAt u (u' z) z)
    (heq : ∀ z : ℂ, 0 < z.im → u' z 1 + I * u' z I = target z)
    (hbd : ∀ s : ℝ, s ≠ 1 → s ≠ -1 → ∃ t : ℝ,
      u s = t * if 1 < s then 2 - I else if -1 < s then I else 2 + I)
    (hM : ∀ z : ℂ, 0 ≤ z.im → z ≠ 1 → z ≠ -1 → ‖u z‖ ≤ M) : False := by
  set F : ℂ → ℂ := fun z => dualSolution z * u z with hF
  set F' : ℂ → ℂ →L[ℝ] ℂ := fun z => dualSolution z • u' z +
    u z • (fderiv ℂ dualSolution z).restrictScalars ℝ with hF'
  have hne : ∀ {z : ℂ}, 0 < z.im → z ≠ 1 ∧ z ≠ -1 := fun {z} h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have hdF : ∀ z : ℂ, 0 < z.im → HasFDerivAt F (F' z) z := fun z hz => by
    have hh := (differentiableAt_dualSolution hz.le (hne hz).1 (hne hz).2).hasFDerivAt
    exact (hh.restrictScalars ℝ).mul (hd z hz)
  have heqF : ∀ z : ℂ, 0 < z.im →
      (F' z 1).re - (F' z I).im = bump z * ‖dualSolution z‖ ^ 2 := fun z hz => by
    have hl : fderiv ℂ dualSolution z I = I * fderiv ℂ dualSolution z 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have : F' z 1 + I * F' z I = dualSolution z * target z := by
      simp only [hF', add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_restrictScalars', hl, ← heq z hz]
      linear_combination (u z * fderiv ℂ dualSolution z 1) * Complex.I_mul_I
    rw [← re_dualSolution_mul_target, ← this]
    simp
    ring
  let Z : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) + (x.2 : ℂ) * I
  have hZ : ∀ x, (Z x).re = x.1 ∧ (Z x).im = x.2 := fun x => by simp [Z]
  let Zl : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hZl : ∀ x, HasFDerivAt Z Zl x := fun x => by
    rw [show Z = Zl from funext fun y => by apply Complex.ext <;> simp [Z, Zl] ]
    exact Zl.hasFDerivAt
  have hZc : Continuous Z := by fun_prop
  set φ : ℝ × ℝ → ℝ := fun x => bump (Z x) * ‖dualSolution (Z x)‖ ^ 2 with hφ
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : ‖Z x - I‖ < 1
    · have hi : 0 < (Z x).im := by
        have := (Complex.abs_im_le_norm _).trans_lt hx
        simp only [Complex.sub_im, Complex.I_im] at this
        linarith [(abs_lt.1 this).1]
      exact (contDiff_bump.continuous.comp hZc).continuousAt.mul
        ((((differentiableAt_dualSolution hi.le (hne hi).1 (hne hi).2).continuousAt.comp
          hZc.continuousAt).norm).pow 2)
    · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const
          ((hZc.sub continuous_const).norm)).mem_nhds
            (show (3 / 4 : ℝ) < ‖Z x - I‖ by linarith [not_lt.1 hx])] with y hy
        simp [φ, bump_eq_zero (le_of_lt hy)]
      exact continuousAt_const.congr hev.symm
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (bump_nonneg _) (by positivity)
  -- the boundary terms over a rectangle
  set side : ℝ → ℝ := fun R => 12 * M * R * (R - 1) ^ (2 * dualExponent) with hside
  set bottom : ℝ → ℝ → ℝ := fun R ε => ∫ x in (-R)..R, (F (Z (x, ε))).im with hbottom
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM I (by simp) (by simp [Complex.ext_iff])
    (by simp [Complex.ext_iff]))
  have hFb : ∀ {R : ℝ}, 2 ≤ R → ∀ {z : ℂ}, 0 < z.im → R ≤ ‖z‖ →
      ‖F z‖ ≤ 3 * M * (R - 1) ^ (2 * dualExponent) := fun {R} hR {z} hz hn => by
    simp only [F, norm_mul]
    calc ‖dualSolution z‖ * ‖u z‖ ≤ 3 * (R - 1) ^ (2 * dualExponent) * M :=
          mul_le_mul (norm_dualSolution_far (by linarith) hn)
            (hM z hz.le (hne hz).1 (hne hz).2) (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      _ = _ := by ring
  have key : ∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      ∫ x in (-(1 / 4) : ℝ)..(1 / 4), ∫ y in (3 / 4 : ℝ)..(5 / 4), φ (x, y) ≤
        side R + bottom R ε := by
    intro R hR ε hε
    have hπ : ε ≤ R := by linarith [hε.2]
    have hRR : -R ≤ R := by linarith
    set P : ℝ × ℝ → ℝ := fun x => (F (Z x)).re
    set Q : ℝ × ℝ → ℝ := fun x => -(F (Z x)).im
    set P' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x => Complex.reCLM.comp ((F' (Z x)).comp Zl)
    set Q' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x => -(Complex.imCLM.comp ((F' (Z x)).comp Zl))
    have hpos : ∀ x : ℝ × ℝ, x ∈ uIcc (-R) R ×ˢ uIcc ε R → 0 < (Z x).im := fun x hx => by
      rw [uIcc_of_le hπ] at hx
      rw [(hZ x).2]
      linarith [hx.2.1, hε.1]
    have hdiv : ∀ x : ℝ × ℝ, x ∈ uIcc (-R) R ×ˢ uIcc ε R →
        P' x (1, 0) + Q' x (0, 1) = φ x := fun x hx => by
      rw [← show (F' (Z x) 1).re - (F' (Z x) I).im = φ x from heqF _ (hpos x hx)]
      have a : Zl ((1, 0) : ℝ × ℝ) = 1 := by apply Complex.ext <;> simp [Zl]
      have b : Zl ((0, 1) : ℝ × ℝ) = I := by apply Complex.ext <;> simp [Zl]
      simp [P', Q', a, b, sub_eq_add_neg]
    have hFc : ContinuousOn (fun x => F (Z x)) (uIcc (-R) R ×ˢ uIcc ε R) := fun x hx =>
      ((hdF _ (hpos x hx)).continuousAt.comp hZc.continuousAt).continuousWithinAt
    have hbox : ∀ x ∈ Ioo (min (-R) R) (max (-R) R) ×ˢ Ioo (min ε R) (max ε R),
        x ∈ uIcc (-R) R ×ˢ uIcc ε R := fun x hx =>
      ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    have e := integral2_divergence_prod_of_hasFDerivAt P Q P' Q' (-R) ε R R
      (Complex.continuous_re.comp_continuousOn hFc)
      (Complex.continuous_im.comp_continuousOn hFc).neg
      (fun x hx => Complex.reCLM.hasFDerivAt.comp x
        ((hdF _ (hpos x (hbox x hx))).comp x (hZl x)))
      (fun x hx => (Complex.imCLM.hasFDerivAt.comp x
        ((hdF _ (hpos x (hbox x hx))).comp x (hZl x))).neg)
      ((hφc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).congr_fun (fun x hx => (hdiv x hx).symm)
          (measurableSet_uIcc.prod measurableSet_uIcc))
    have hlow : ∫ x in (-(1 / 4) : ℝ)..(1 / 4), ∫ y in (3 / 4 : ℝ)..(5 / 4), φ (x, y) ≤
        ∫ x in (-R)..R, ∫ y in ε..R, P' (x, y) (1, 0) + Q' (x, y) (0, 1) := by
      have e2 : ∀ x ∈ uIcc (-R) R, ∫ y in ε..R, P' (x, y) (1, 0) + Q' (x, y) (0, 1) =
          ∫ y in ε..R, φ (x, y) := fun x hx =>
        intervalIntegral.integral_congr fun y hy => hdiv (x, y) ⟨hx, hy⟩
      rw [intervalIntegral.integral_congr e2]
      have hout : ∀ a b : ℝ, Continuous fun x => ∫ y in a..b, φ (x, y) := fun a b =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφc a b
      calc _ ≤ ∫ x in (-(1 / 4) : ℝ)..(1 / 4), ∫ y in ε..R, φ (x, y) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((hout _ _).intervalIntegrable _ _) ((hout _ _).intervalIntegrable _ _) fun x _ => ?_
            exact intervalIntegral.integral_mono_interval (by linarith [hε.2]) (by norm_num)
              (by linarith) (Eventually.of_forall fun y => hφ0 _)
              ((hφc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
            (Eventually.of_forall fun x =>
              intervalIntegral.integral_nonneg hπ fun y _ => hφ0 _)
            ((hout _ _).intervalIntegrable _ _)
    refine hlow.trans ?_
    rw [e]
    have hbound : ∀ (a b : ℝ) (g : ℝ → ℂ),
        (∀ t ∈ Ι a b, ‖g t‖ ≤ 3 * M * (R - 1) ^ (2 * dualExponent)) →
        |∫ t in a..b, (g t).re| ≤ 3 * M * (R - 1) ^ (2 * dualExponent) * |b - a| ∧
          |∫ t in a..b, (g t).im| ≤ 3 * M * (R - 1) ^ (2 * dualExponent) * |b - a| := fun a b g h =>
      ⟨intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => (g t).re)
          fun t ht => (Complex.abs_re_le_norm _).trans (h t ht),
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => (g t).im)
          fun t ht => (Complex.abs_im_le_norm _).trans (h t ht)⟩
    have b1 := (hbound ε R (fun y => F (Z (R, y))) fun y hy => by
      rw [uIoc_of_le hπ] at hy
      refine hFb hR (by rw [(hZ _).2]; linarith [hy.1, hε.1]) ?_
      exact le_trans (by simp [Z, abs_of_pos (show 0 < R by linarith)])
        (Complex.abs_re_le_norm _)).1
    have b2 := (hbound ε R (fun y => F (Z (-R, y))) fun y hy => by
      rw [uIoc_of_le hπ] at hy
      refine hFb hR (by rw [(hZ _).2]; linarith [hy.1, hε.1]) ?_
      exact le_trans (by simp [Z, abs_of_pos (show 0 < R by linarith)])
        (Complex.abs_re_le_norm _)).1
    have b3 := (hbound (-R) R (fun x => F (Z (x, R))) fun x _ => by
      refine hFb hR (by rw [(hZ _).2]; linarith) ?_
      exact le_trans (by simp [Z, abs_of_pos (show 0 < R by linarith)])
        (Complex.abs_im_le_norm _)).2
    have hk : 0 ≤ 3 * M * (R - 1) ^ (2 * dualExponent) := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ R - 1 by linarith) (2 * dualExponent)
      positivity
    rw [abs_of_nonneg (show 0 ≤ R - ε by linarith)] at b1 b2
    rw [show |R - -R| = 2 * R by rw [abs_of_nonneg (by linarith)]; ring] at b3
    simp only [P, Q, intervalIntegral.integral_neg, hbottom, hside]
    have := abs_le.1 b1
    have := abs_le.1 b2
    have := abs_le.1 b3
    have : 3 * M * (R - 1) ^ (2 * dualExponent) * (R - ε) ≤
        3 * M * (R - 1) ^ (2 * dualExponent) * R :=
      mul_le_mul_of_nonneg_left (by linarith [hε.1]) hk
    linarith
  -- the integral is positive
  have hc0 : 0 < ∫ x in (-(1 / 4) : ℝ)..(1 / 4), ∫ y in (3 / 4 : ℝ)..(5 / 4), φ (x, y) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφc _
        _).intervalIntegrable _ _) (fun x hx => ?_) (by norm_num)
    · refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hφc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (fun y hy => ?_) (by norm_num)
      · refine mul_pos ?_ (pow_pos (norm_pos_iff.2 (dualSolution_ne_zero _)) 2)
        have : ‖Z (x, y) - I‖ ^ 2 ≤ 1 / 4 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Z]
          nlinarith [hx.1, hx.2, hy.1, hy.2]
        exact Real.smoothTransition.pos_of_pos (by linarith)
  -- the sides vanish in the limit
  have hlim : Tendsto side atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => (R - 1) ^ (-(-2 * dualExponent - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith [dualExponent_mem.2])).comp
        (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine squeeze_zero' ?_ ?_ (by simpa using h0.const_mul (24 * M))
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ R - 1 by linarith) (2 * dualExponent)
      simp only [side]
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      simp only [side]
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ R - 1 by linarith) (2 * dualExponent)
      have : R * (R - 1) ^ (2 * dualExponent) ≤ 2 * (R - 1) * (R - 1) ^ (2 * dualExponent) :=
        mul_le_mul_of_nonneg_right (by linarith) this
      nlinarith
  obtain ⟨R, hR, hsR⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hlim.eventually (eventually_lt_nhds (half_pos hc0)))).exists
  -- so does the bottom
  have hbot : Tendsto (bottom R) (𝓝[>] 0) (𝓝 0) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 ∧ x ≠ -1 := by
      filter_upwards [Measure.ae_ne volume (1 : ℝ), Measure.ae_ne volume (-1 : ℝ)] with x a b
      exact ⟨a, b⟩
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := -R) (b := R) (F := fun ε x => (F (Z (x, ε))).im) (f := fun _ => (0 : ℝ))
      (l := 𝓝[>] (0 : ℝ))
      (fun x => 3 * M * (|x - 1| ^ dualExponent + |x + 1| ^ dualExponent)) ?_ ?_ ?_ ?_
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      exact Complex.continuous_im.comp_continuousOn fun x _ =>
        (ContinuousAt.comp' (f := fun y => Z (y, ε))
          (hdF (Z (x, ε)) (by rw [(hZ _).2]; exact hε)).continuousAt
          (hZc.comp (continuous_id.prodMk continuous_const)).continuousAt).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hae] with x hx _
      refine (Complex.abs_im_le_norm _).trans ?_
      have hz : 0 < (Z (x, ε)).im := by rw [(hZ _).2]; exact hε
      have := norm_dualSolution_near (z := Z (x, ε)) (by rw [(hZ _).1]; exact hx.1)
        (by rw [(hZ _).1]; exact hx.2)
      rw [(hZ _).1] at this
      simp only [F, norm_mul]
      calc _ ≤ 3 * (|x - 1| ^ dualExponent + |x + 1| ^ dualExponent) * M :=
            mul_le_mul this (hM _ hz.le (hne hz).1 (hne hz).2) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have h1 := (intervalIntegrable_abs_rpow dualExponent_mem.1 (-R - 1) (R - 1)).comp_sub_right 1
      have h2 := (intervalIntegrable_abs_rpow dualExponent_mem.1 (-R + 1) (R + 1)).comp_add_right 1
      simp only [sub_add_cancel, add_sub_cancel_right] at h1 h2
      exact (h1.add h2).const_mul (3 * M)
    · filter_upwards [hae] with x hx _
      have hcont : ContinuousWithinAt (fun z => (F z).im) upperHalf (x : ℂ) := by
        refine Complex.continuous_im.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.mul ?_ (hc x hx.1 hx.2))
        exact (differentiableAt_dualSolution (z := (x : ℂ)) (by simp)
          (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)).continuousAt.continuousWithinAt
      have hval : (F (x : ℂ)).im = 0 := by
        obtain ⟨t, ht⟩ := hbd x hx.1 hx.2
        simp only [F, ht]
        rw [mul_left_comm, Complex.im_ofReal_mul, dualSolution_boundary hx.1 hx.2, mul_zero]
      have ht : Tendsto (fun ε : ℝ => Z (x, ε)) (𝓝[>] 0) (𝓝[upperHalf] (x : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((hZc.comp (continuous_const.prodMk continuous_id)).tendsto' 0 _ (by simp [Z])).mono_left
            nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with ε hε
              show (0 : ℝ) ≤ (Z (x, ε)).im
              rw [(hZ _).2]
              exact le_of_lt hε)
      have := hcont.tendsto.comp ht
      rwa [hval] at this
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨ε, hε, hbε⟩ := (hev.and (hbot.eventually (eventually_lt_nhds (half_pos hc0)))).exists
  linarith [key R hR ε hε]

end ContactCurves.EnhancedRegularity

end
