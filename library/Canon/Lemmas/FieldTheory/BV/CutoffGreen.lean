/-
The cut-off Green function of the second derivative on the line.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The cut-off Green function

For a smooth even cut-off `f` equal to one near `0` the function `|z| f(z) / 2` is a fundamental
solution of the second derivative up to a smooth remainder with compact support.
-/

open scoped ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

namespace CutoffGreen

variable (f : ContDiffBump (0 : ℝ))

/-- The kernel `|z| f(z) / 2`. -/
def green (z : ℝ) : ℝ := |z| / 2 * f z

/-- The smooth function `z f(z) / 2`, which is the kernel on the positive half line. -/
def linPart (z : ℝ) : ℝ := z / 2 * f z

/-- The second derivative of the kernel away from `0`. -/
def remainder (z : ℝ) : ℝ :=
  if 0 ≤ z then deriv (deriv (linPart f)) z else -deriv (deriv (linPart f)) z

theorem contDiff_linPart : ContDiff ℝ ∞ (linPart f) :=
  (contDiff_id.div_const 2).mul f.contDiff

theorem contDiff_deriv_linPart : ContDiff ℝ ∞ (deriv (linPart f)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_linPart f)).2

theorem contDiff_deriv2_linPart : ContDiff ℝ ∞ (deriv (deriv (linPart f))) :=
  (contDiff_infty_iff_deriv.1 (contDiff_deriv_linPart f)).2

theorem linPart_eventuallyEq : linPart f =ᶠ[𝓝 0] fun z => z / 2 :=
  f.eventuallyEq_one.mono fun z hz => by simp [linPart, hz]

theorem deriv_linPart_eventuallyEq : deriv (linPart f) =ᶠ[𝓝 0] fun _ => 1 / 2 :=
  (linPart_eventuallyEq f).deriv.trans (Eventually.of_forall fun z => by simp)

theorem deriv2_linPart_eventuallyEq : deriv (deriv (linPart f)) =ᶠ[𝓝 0] fun _ => 0 :=
  (deriv_linPart_eventuallyEq f).deriv.trans (Eventually.of_forall fun z => by simp)

theorem hasCompactSupport_linPart : HasCompactSupport (linPart f) :=
  f.hasCompactSupport.mul_left

theorem continuous_green : Continuous (green f) :=
  (continuous_abs.div_const 2).mul f.continuous

theorem green_nonneg (z : ℝ) : 0 ≤ green f z :=
  mul_nonneg (div_nonneg (abs_nonneg z) two_pos.le) f.nonneg

theorem green_neg (z : ℝ) : green f (-z) = green f z := by
  simp [green, f.neg]

/-- The kernel is nonzero inside the interval of the cut-off, off `0`. -/
theorem green_pos {z : ℝ} (hz : z ≠ 0) (h : |z| < f.rOut) : 0 < green f z :=
  mul_pos (div_pos (abs_pos.2 hz) two_pos)
    (f.pos_of_mem_ball (by simpa [Real.dist_eq] using h))

theorem green_eq_zero {z : ℝ} (h : f.rOut ≤ |z|) : green f z = 0 := by
  simp [green, f.zero_of_le_dist (x := z) (by simpa [Real.dist_eq] using h)]

theorem hasCompactSupport_green : HasCompactSupport (green f) :=
  f.hasCompactSupport.mul_left

/-- The remainder is smooth. -/
theorem contDiff_remainder : ContDiff ℝ ∞ (remainder f) := by
  have h := contDiff_deriv2_linPart f
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact h.neg.contDiffAt.congr_of_eventuallyEq <|
      (eventually_lt_nhds hz).mono fun y hy => by simp [remainder, not_le.2 hy]
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
      (deriv2_linPart_eventuallyEq f).mono fun y hy => by simp [remainder, hy]
  · exact h.contDiffAt.congr_of_eventuallyEq <|
      (eventually_gt_nhds hz).mono fun y hy => by simp [remainder, hy.le]

theorem deriv2_linPart_neg (z : ℝ) :
    deriv (deriv (linPart f)) (-z) = -deriv (deriv (linPart f)) z := by
  have h0 : linPart f = fun y => -linPart f (-y) := funext fun y => by simp [linPart, f.neg]; ring
  have h1 : deriv (linPart f) = fun y => deriv (linPart f) (-y) := funext fun y => by
    conv_lhs => rw [h0]
    simp [deriv.fun_neg, deriv_comp_neg]
  conv_rhs => rw [h1]
  simp [deriv_comp_neg]

/-- The remainder is even. -/
theorem remainder_neg (z : ℝ) : remainder f (-z) = remainder f z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [remainder, hz.le, not_le.2 hz, deriv2_linPart_neg]
  · simp
  · simp [remainder, not_le.2 hz, hz.le, deriv2_linPart_neg]

theorem hasCompactSupport_remainder : HasCompactSupport (remainder f) :=
  HasCompactSupport.intro (hasCompactSupport_linPart f).deriv.deriv fun z hz => by
    simp [remainder, image_eq_zero_of_notMem_tsupport hz]

variable {f}

/-- Integration by parts twice on the two half lines. -/
theorem integral_linPart {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ z in Ioi 0, linPart f z * deriv (deriv g) z =
        g 0 / 2 + ∫ z in Ioi 0, deriv (deriv (linPart f)) z * g z) ∧
      (∫ z in Iic 0, linPart f z * deriv (deriv g) z =
        -(g 0 / 2) + ∫ z in Iic 0, deriv (deriv (linPart f)) z * g z) := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 hg').2
  set W : ℝ → ℝ := fun z => linPart f z * deriv g z - deriv (linPart f) z * g z with hW
  have hWs : ContDiff ℝ 1 W :=
    (((contDiff_linPart f).mul hg').sub ((contDiff_deriv_linPart f).mul hg)).of_le (by simp)
  have hWc : HasCompactSupport W :=
    HasCompactSupport.intro hgc fun z hz => by
      have : deriv g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_deriv_subset h)
      simp [hW, this, image_eq_zero_of_notMem_tsupport hz]
  have hWd : deriv W = fun z => linPart f z * deriv (deriv g) z -
      deriv (deriv (linPart f)) z * g z := funext fun z => by
    refine ((((contDiff_linPart f).differentiable (by simp) z).hasDerivAt.mul
      (hg'.differentiable (by simp) z).hasDerivAt).sub
      (((contDiff_deriv_linPart f).differentiable (by simp) z).hasDerivAt.mul
        (hg.differentiable (by simp) z).hasDerivAt)).deriv.trans ?_
    ring
  have h0 : W 0 = -(g 0 / 2) := by
    simp [hW, linPart, (deriv_linPart_eventuallyEq f).eq_of_nhds]
    ring
  have i1 : Integrable fun z => linPart f z * deriv (deriv g) z :=
    ((contDiff_linPart f).continuous.mul hg''.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_linPart f).mul_right
  have i2 : Integrable fun z => deriv (deriv (linPart f)) z * g z :=
    ((contDiff_deriv2_linPart f).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  refine ⟨?_, ?_⟩
  · have h := hWc.integral_Ioi_deriv_eq hWs 0
    rw [hWd, integral_sub i1.integrableOn i2.integrableOn, h0] at h
    linarith
  · have h := hWc.integral_Iic_deriv_eq hWs 0
    rw [hWd, integral_sub i1.integrableOn i2.integrableOn, h0] at h
    linarith

/-- The kernel inverts the second derivative up to the remainder. -/
theorem integral_green_mul_deriv_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ z, green f z * deriv (deriv g) z = g 0 + ∫ z, remainder f z * g z := by
  have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hg).2).2
  have i1 : Integrable fun z => green f z * deriv (deriv g) z :=
    ((continuous_green f).mul hg''.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_green f).mul_right
  have i2 : Integrable fun z => remainder f z * g z :=
    ((contDiff_remainder f).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  have e : Ioi (0 : ℝ) = (Iic 0)ᶜ := compl_Iic.symm
  rw [← integral_add_compl measurableSet_Iic i1, ← e,
    ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) i2, ← e]
  obtain ⟨hp, hn⟩ := integral_linPart (f := f) hg hgc
  have a1 : ∫ z in Iic 0, green f z * deriv (deriv g) z =
      -∫ z in Iic 0, linPart f z * deriv (deriv g) z := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
    simp [green, linPart, abs_of_nonpos (mem_Iic.1 hz)]
    ring
  have a2 : ∫ z in Ioi 0, green f z * deriv (deriv g) z =
      ∫ z in Ioi 0, linPart f z * deriv (deriv g) z :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz => by
      simp [green, linPart, abs_of_pos (mem_Ioi.1 hz)]
  have b1 : ∫ z in Iic 0, remainder f z * g z =
      -∫ z in Iic 0, deriv (deriv (linPart f)) z * g z := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
    rcases (mem_Iic.1 hz).lt_or_eq with h | rfl
    · simp [remainder, not_le.2 h]
    · simp [remainder, (deriv2_linPart_eventuallyEq f).eq_of_nhds]
  have b2 : ∫ z in Ioi 0, remainder f z * g z =
      ∫ z in Ioi 0, deriv (deriv (linPart f)) z * g z :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz => by simp [remainder, (mem_Ioi.1 hz).le]
  rw [a1, a2, b1, b2, hp, hn]
  ring

theorem tsupport_linPart_subset : tsupport (linPart f) ⊆ Metric.closedBall 0 f.rOut :=
  (closure_mono (Function.support_mul_subset_right _ _)).trans f.tsupport_eq.le

/-- The remainder vanishes outside the cut-off. -/
theorem remainder_eq_zero {z : ℝ} (hz : f.rOut < |z|) : remainder f z = 0 := by
  have : z ∉ tsupport (deriv (deriv (linPart f))) := fun h => by
    have h2 := tsupport_linPart_subset (tsupport_deriv_subset (tsupport_deriv_subset h))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h2
    linarith
  simp [remainder, image_eq_zero_of_notMem_tsupport this]

/-- The remainder has total mass `-1`. -/
theorem integral_remainder : ∫ z, remainder f z = -1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨f.rOut + 1, f.rOut + 2, by linarith [f.rOut_pos], by linarith⟩
  have h := integral_green_mul_deriv_deriv (f := f) χ.contDiff χ.hasCompactSupport
  have h1 : ∀ z, green f z * deriv (deriv (χ : ℝ → ℝ)) z = 0 := fun z => by
    rcases le_or_gt f.rOut |z| with hz | hz
    · rw [green_eq_zero f hz, zero_mul]
    · have : (χ : ℝ → ℝ) =ᶠ[𝓝 z] fun _ => 1 :=
        χ.eventuallyEq_one_of_mem_ball (by
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, χ]
          linarith)
      rw [this.deriv.deriv_eq, deriv_const', deriv_const, mul_zero]
  have h2 : ∀ z, remainder f z * χ z = remainder f z := fun z => by
    rcases le_or_gt |z| f.rOut with hz | hz
    · rw [χ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, χ]
        linarith), mul_one]
    · rw [remainder_eq_zero hz, zero_mul]
  simp only [h1, h2, integral_zero] at h
  rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] at h
  linarith

/-! ### The kernel in two variables -/

theorem deriv_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    deriv (fun t => g (t, b)) a = fderiv ℝ g (a, b) (1, 0) :=
  ((hg.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv

theorem deriv2_fst {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    deriv (deriv fun t => g (t, b)) a =
      fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) (a, b) (1, 0) := by
  rw [show (deriv fun t => g (t, b)) = fun t => fderiv ℝ g (t, b) (1, 0) from
    funext fun t => deriv_fst hg t b]
  exact deriv_fst ((hg.fderiv_right (by simp)).clm_apply contDiff_const) a b

/-- The kernel in two variables inverts the second derivative in the first one, up to the smooth
remainder. -/
theorem integral_green_sub_mul_deriv_deriv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ p : ℝ × ℝ, green f (p.1 - p.2) * deriv (deriv fun t => g (t, p.2)) p.1 =
      (∫ b, g (b, b)) + ∫ p : ℝ × ℝ, remainder f (p.1 - p.2) * g p := by
  have hsub : Continuous fun p : ℝ × ℝ => p.1 - p.2 := continuous_fst.sub continuous_snd
  have hd1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ g q (1, 0) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p (1, 0) :=
    (hd1.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport fun p : ℝ × ℝ =>
      fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p (1, 0) :=
    (hgc.fderiv_apply ℝ (1, 0)).fderiv_apply ℝ (1, 0)
  have i1 : Integrable fun p : ℝ × ℝ =>
      green f (p.1 - p.2) * deriv (deriv fun t => g (t, p.2)) p.1 := by
    simp only [deriv2_fst hg]
    exact (((continuous_green f).comp hsub).mul hd.continuous).integrable_of_hasCompactSupport
      hdc.mul_left
  have i2 : Integrable fun p : ℝ × ℝ => remainder f (p.1 - p.2) * g p :=
    (((contDiff_remainder f).continuous.comp hsub).mul hg.continuous)
      |>.integrable_of_hasCompactSupport hgc.mul_left
  have i3 : Integrable fun b => g (b, b) :=
    (hg.continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hgc.image continuous_fst) fun b hb =>
        show g (b, b) = 0 from
          image_eq_zero_of_notMem_tsupport fun h => hb ⟨(b, b), h, rfl⟩)
  have key : ∀ b : ℝ, ∫ a, green f (a - b) * deriv (deriv fun t => g (t, b)) a =
      g (b, b) + ∫ a, remainder f (a - b) * g (a, b) := fun b => by
    rw [← integral_add_right_eq_self _ b, ← integral_add_right_eq_self
      (fun a => remainder f (a - b) * g (a, b)) b]
    simp only [add_sub_cancel_right]
    have hb : ContDiff ℝ ∞ fun z => g (z + b, b) :=
      hg.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)
    have hbc : HasCompactSupport fun z => g (z + b, b) :=
      HasCompactSupport.intro (hgc.image (continuous_fst.sub continuous_snd)) fun z hz =>
        image_eq_zero_of_notMem_tsupport fun h => hz ⟨(z + b, b), h, by simp⟩
    have h := integral_green_mul_deriv_deriv (f := f) hb hbc
    simp only [zero_add] at h
    rw [← h]
    congr 1
    funext z
    rw [show (deriv fun z => g (z + b, b)) = fun z => deriv (fun t => g (t, b)) (z + b) from
      funext fun z => deriv_comp_add_const (fun t => g (t, b)) b z, deriv_comp_add_const]
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  simp only [key]
  exact integral_add i3 i2.integral_prod_right

/-- The same in the second variable. -/
theorem integral_green_sub_mul_deriv_deriv' {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∫ p : ℝ × ℝ, green f (p.1 - p.2) * deriv (deriv fun t => g (p.1, t)) p.2 =
      (∫ b, g (b, b)) + ∫ p : ℝ × ℝ, remainder f (p.1 - p.2) * g p := by
  have h := integral_green_sub_mul_deriv_deriv (f := f) (g := g ∘ Prod.swap)
    (hg.comp (contDiff_snd.prodMk contDiff_fst)) (hgc.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))
  simp only [Function.comp_apply, Prod.swap_prod_mk, Measure.volume_eq_prod] at h ⊢
  rw [← integral_prod_swap, ← integral_prod_swap (fun p : ℝ × ℝ => remainder f (p.1 - p.2) *
    g p.swap)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext p
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← green_neg, neg_sub]
  · congr 2
    funext p
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
    rw [← remainder_neg, neg_sub]

end CutoffGreen
