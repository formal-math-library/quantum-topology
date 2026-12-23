/-
The tube which turns a small disc of one sheet back onto a parallel sheet.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The turning tube

In `ℂ × ℂ` the plane `w = 0` less the disc of radius `r m e` and the plane `w = h` less a disc
are joined by a thickened tube over the radii: the parameter circle of radius `s = m exp u` goes
to the circle of radius `r m exp (φ u)` at the height `h (1 - τ u)`, where `τ` rises from `0` to
`1` and `φ u = |u|` away from `0`.  The fibre makes half a turn on the way, so that beyond both
ends the map is linear in the fibre.

## Main definitions and results

* `DiscEmbedding.turnMap`: the tube.
* `DiscEmbedding.turnMap_of_le`, `turnMap_of_ge`: it beyond its two ends.
* `DiscEmbedding.injective_fderiv_turnMap`: it is immersed.
* `DiscEmbedding.turnMap_zero_inj`: its core is embedded.
-/

open Set Filter Function Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- The share of the lower sheet at the logarithmic radius `u`. -/
def turnShare (u : ℝ) : ℝ := Real.smoothTransition ((u + 1) / 2)

/-- The logarithm of the radius of the tube: `|u|`, rounded at `0`. -/
def turnLog (u : ℝ) : ℝ := u * (2 * turnShare u - 1)

/-- The height of the tube. -/
def turnHeight (h u : ℝ) : ℝ := h * (1 - turnShare u)

/-- The fibre coordinate of the tube: scaled, and turned by a half turn from one end to the
other. -/
def turnFibre (r lam u : ℝ) (v : ℂ) : ℂ :=
  (turnShare u * r + (1 - turnShare u) * lam : ℝ) *
    exp ((Real.pi * (1 - turnShare u) : ℝ) * I) * v

/-- **The turning tube.** -/
def turnMap (r h m lam : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let u := Real.log (‖q.1‖ / m)
  (((r * m * Real.exp (turnLog u) - deriv (turnHeight h) u * (turnFibre r lam u q.2).re) /
      ‖q.1‖) • q.1,
    ⟨turnHeight h u + deriv turnLog u * (turnFibre r lam u q.2).re,
      (turnFibre r lam u q.2).im⟩)

variable {r h m lam u : ℝ}

/-- Above `1` the share is one. -/
theorem turnShare_of_one_le (hu : 1 ≤ u) : turnShare u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Below `-1` the share is zero. -/
theorem turnShare_of_le_neg_one (hu : u ≤ -1) : turnShare u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The share lies between zero and one. -/
theorem turnShare_mem (u : ℝ) : turnShare u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The share is monotone. -/
theorem monotone_turnShare : Monotone turnShare := fun a b hab =>
  Real.smoothTransition.monotone (by linarith)

/-- The share at `-u` is the rest of that at `u`. -/
theorem turnShare_neg (u : ℝ) : turnShare (-u) = 1 - turnShare u := by
  simp only [turnShare, Real.smoothTransition]
  have hd := Real.smoothTransition.pos_denom ((u + 1) / 2)
  rw [show 1 - (u + 1) / 2 = (-u + 1) / 2 by ring] at hd ⊢
  rw [show 1 - (-u + 1) / 2 = (u + 1) / 2 by ring, one_sub_div hd.ne', add_sub_cancel_left,
    add_comm (expNegInvGlue ((-u + 1) / 2))]

/-- Right of the middle the lower sheet has more than half. -/
theorem half_lt_turnShare (hu : 0 < u) : 1 / 2 < turnShare u := by
  have hd := Real.smoothTransition.pos_denom ((u + 1) / 2)
  rw [turnShare, Real.smoothTransition, lt_div_iff₀ hd]
  have : expNegInvGlue (1 - (u + 1) / 2) < expNegInvGlue ((u + 1) / 2) := by
    rcases le_or_gt (1 - (u + 1) / 2) 0 with h0 | h0
    · rw [expNegInvGlue.zero_of_nonpos h0]
      exact expNegInvGlue.pos_of_pos (by linarith)
    · simp only [expNegInvGlue, not_le.2 h0, not_le.2 (show 0 < (u + 1) / 2 by linarith),
        if_false, Real.exp_lt_exp, neg_lt_neg_iff]
      exact inv_strictAnti₀ h0 (by linarith)
  linarith

/-- The share is smooth. -/
theorem contDiff_turnShare : ContDiff ℝ ∞ turnShare :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The share has positive speed in the middle. -/
theorem deriv_turnShare_zero_pos : 0 < deriv turnShare 0 := by
  have hg : HasDerivAt expNegInvGlue (Real.exp (-2) * 4) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-2) * 4) (1 / 2) := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        ((hasDerivAt_inv (show (1 / 2 : ℝ) ≠ 0 by norm_num)).neg).exp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    simp [expNegInvGlue, hx.not_ge]
  have h1 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x)) (-(Real.exp (-2) * 4)) (1 / 2) := by
    have := HasDerivAt.comp (1 / 2 : ℝ) (h := fun x : ℝ => 1 - x) (h₂ := expNegInvGlue)
      (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact hg)
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)
    simpa [Function.comp_def] using this
  have hv : expNegInvGlue (1 / 2) = Real.exp (-2) := by simp [expNegInvGlue]
  have h2 : HasDerivAt Real.smoothTransition
      ((Real.exp (-2) * 4 * (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) -
        expNegInvGlue (1 / 2) * (Real.exp (-2) * 4 + -(Real.exp (-2) * 4))) /
        (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) ^ 2) (1 / 2) :=
    hg.div (hg.add h1) (Real.smoothTransition.pos_denom _).ne'
  have h3 := h2.comp_of_eq (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2)
    (by norm_num)
  rw [show deriv turnShare 0 = _ from h3.deriv, hv, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hv]
  simp
  positivity

/-- The height is smooth. -/
theorem contDiff_turnHeight (h : ℝ) : ContDiff ℝ ∞ (turnHeight h) :=
  contDiff_const.mul (contDiff_const.sub contDiff_turnShare)

/-- The logarithm of the radius is smooth. -/
theorem contDiff_turnLog : ContDiff ℝ ∞ turnLog :=
  contDiff_id.mul ((contDiff_const.mul contDiff_turnShare).sub contDiff_const)

/-- The logarithm of the radius is even. -/
theorem turnLog_neg (u : ℝ) : turnLog (-u) = turnLog u := by
  rw [turnLog, turnLog, turnShare_neg]
  ring

/-- Above `1` the tube has straightened. -/
theorem turnLog_of_one_le (hu : 1 ≤ u) : turnLog u = u := by
  simp [turnLog, turnShare_of_one_le hu]; ring

/-- The logarithm of the radius is at most `|u|`. -/
theorem turnLog_le_abs (u : ℝ) : turnLog u ≤ |u| := by
  obtain ⟨h0, h1⟩ := turnShare_mem u
  refine (le_abs_self _).trans ?_
  rw [turnLog, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The speed of the height. -/
theorem deriv_turnHeight (h u : ℝ) : deriv (turnHeight h) u = -(h * deriv turnShare u) := by
  have := (((contDiff_turnShare.differentiable (by simp) u).hasDerivAt.const_sub 1).const_mul h)
  rw [show deriv (turnHeight h) u = _ from this.deriv, mul_neg]

/-- The speed of the logarithm of the radius. -/
theorem deriv_turnLog (u : ℝ) :
    deriv turnLog u = 2 * turnShare u - 1 + u * (2 * deriv turnShare u) := by
  have := (hasDerivAt_id' u).mul
    (((contDiff_turnShare.differentiable (by simp) u).hasDerivAt.const_mul 2).sub_const 1)
  rw [show deriv turnLog u = _ from this.deriv, one_mul]

/-- The radius grows on the right. -/
theorem deriv_turnLog_pos (hu : 0 < u) : 0 < deriv turnLog u := by
  rw [deriv_turnLog]
  have := half_lt_turnShare hu
  have : 0 ≤ u * (2 * deriv turnShare u) :=
    mul_nonneg hu.le (mul_nonneg two_pos.le monotone_turnShare.deriv_nonneg)
  linarith

/-- The profile is regular. -/
theorem sq_deriv_turnLog_add_sq_deriv_turnHeight_pos (hh : h ≠ 0) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    0 < c * deriv turnLog u ^ 2 + deriv (turnHeight h) u ^ 2 := by
  rcases lt_trichotomy 0 u with hu | hu | hu
  · have := deriv_turnLog_pos hu
    positivity
  · subst hu
    have := deriv_turnShare_zero_pos
    rw [deriv_turnHeight, neg_sq]
    have : h * deriv turnShare 0 ≠ 0 := mul_ne_zero hh this.ne'
    positivity
  · have h1 : deriv turnLog u = -deriv turnLog (-u) := by
      have h2 := deriv_comp_neg (f := turnLog) (x := u)
      simp only [turnLog_neg] at h2
      exact h2
    have := deriv_turnLog_pos (neg_pos.2 hu)
    rw [h1, neg_sq]
    positivity

/-- The logarithm of the radius increases on the right. -/
theorem strictMonoOn_turnLog : StrictMonoOn turnLog (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_turnLog.continuous.continuousOn fun u hu => by
    rw [interior_Ici] at hu
    exact deriv_turnLog_pos hu

/-- Beyond the outer end the tube is the lower sheet. -/
theorem turnMap_of_le (hm : 0 < m) {y : ℂ} (hy : m * Real.exp 1 ≤ ‖y‖) (v : ℂ) :
    turnMap r h m lam (y, v) = (r • y, r • v) := by
  have hy0 : 0 < ‖y‖ := (mul_pos hm (Real.exp_pos 1)).trans_le hy
  have hu : 1 ≤ Real.log (‖y‖ / m) := by
    rw [Real.le_log_iff_exp_le (div_pos hy0 hm), le_div_iff₀ hm]
    linarith
  set u := Real.log (‖y‖ / m) with hudef
  have hfl : ∀ t, 1 ≤ t → deriv turnShare t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
      rw [turnShare_of_one_le ht]; exact (turnShare_mem s).2)
  have hR : r * m * Real.exp (turnLog u) = r * ‖y‖ := by
    rw [turnLog_of_one_le hu, hudef, Real.exp_log (div_pos hy0 hm)]
    field_simp
  simp only [turnMap, ← hudef, hR, deriv_turnHeight, deriv_turnLog, hfl _ hu, turnHeight,
    turnFibre, turnShare_of_one_le hu]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [mul_div_cancel_right₀ r hy0.ne']
  · simp
    norm_num
  · simp

/-- Beyond the inner end it is the upper sheet, turned inside out. -/
theorem turnMap_of_ge (hm : 0 < m) {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ ≤ m / Real.exp 1) (v : ℂ) :
    turnMap r h m lam (y, v) = ((r * m ^ 2 / ‖y‖ ^ 2) • y, (h : ℂ) + lam • conj v) := by
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hu : Real.log (‖y‖ / m) ≤ -1 := by
    rw [Real.log_le_iff_le_exp (div_pos hy1 hm), div_le_iff₀ hm, Real.exp_neg]
    rwa [inv_mul_eq_div]
  set u := Real.log (‖y‖ / m) with hudef
  have hfl : ∀ t, t ≤ -1 → deriv turnShare t = 0 := fun t ht =>
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
      rw [turnShare_of_le_neg_one ht]; exact (turnShare_mem s).1)
  have hlog : turnLog u = -u := by simp [turnLog, turnShare_of_le_neg_one hu]
  have hR : r * m * Real.exp (turnLog u) = r * m ^ 2 / ‖y‖ := by
    rw [hlog, Real.exp_neg, hudef, Real.exp_log (div_pos hy1 hm)]
    field_simp
  simp only [turnMap, ← hudef, hR, deriv_turnHeight, deriv_turnLog, hfl _ hu, turnHeight,
    turnFibre, turnShare_of_le_neg_one hu]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [mul_zero, neg_zero, zero_mul, sub_zero]
    rw [div_div, ← pow_two]
  · simp
  · simp

/-- The tube is smooth away from the centre. -/
theorem contDiffAt_turnMap (hm : 0 < m) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (turnMap r h m lam) q := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q := contDiffAt_fst.norm ℝ hq
  have hu : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Real.log (‖p.1‖ / m)) q :=
    (hn.div_const m).log (div_pos (norm_pos_iff.2 hq) hm).ne'
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => f (Real.log (‖p.1‖ / m))) q :=
    fun hf => hf.contDiffAt.comp q hu
  have hτ := hc contDiff_turnShare
  have hw : ContDiffAt ℝ ∞
      (fun p : ℂ × ℂ => turnFibre r lam (Real.log (‖p.1‖ / m)) p.2) q := by
    refine ((ofRealCLM.contDiff.contDiffAt.comp q ((hτ.mul contDiffAt_const).add
      ((contDiffAt_const.sub hτ).mul contDiffAt_const))).mul ?_).mul contDiffAt_snd
    exact ((ofRealCLM.contDiff.contDiffAt.comp q
      (contDiffAt_const.mul (contDiffAt_const.sub hτ))).mul contDiffAt_const).cexp
  have hre := reCLM.contDiff.contDiffAt.comp q hw
  have him := imCLM.contDiff.contDiffAt.comp q hw
  have hsym : ContDiff ℝ ∞ (equivRealProdCLM.symm : ℝ × ℝ → ℂ) := equivRealProdCLM.symm.contDiff
  refine ContDiffAt.prodMk ?_ (hsym.contDiffAt.comp q
    (((hc (contDiff_turnHeight h)).add
      ((hc (contDiff_infty_iff_deriv.1 contDiff_turnLog).2).mul hre)).prodMk him))
  refine ContDiffAt.smul (𝕜' := ℝ) ?_ contDiffAt_fst
  exact ((contDiffAt_const.mul (hc contDiff_turnLog).exp).sub
    ((hc (contDiff_infty_iff_deriv.1 (contDiff_turnHeight h)).2).mul hre)).div hn
      (norm_ne_zero_iff.2 hq)

/-- The tube is immersed along its core. -/
theorem injective_fderiv_turnMap (hr : 0 < r) (hh : h ≠ 0) (hm : 0 < m) (hlam : 0 < lam) {y : ℂ}
    (hy : y ≠ 0) : Injective (fderiv ℝ (turnMap r h m lam) (y, 0)) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  set c : ℝ → ℂ × ℂ := fun s => (y, 0) + s • d with hc
  have hc' : HasDerivAt c d 0 := by
    simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add ((y, 0) : ℂ × ℂ)
  have hQ : HasDerivAt (fun s => turnMap r h m lam (c s)) (0 : ℂ × ℂ) 0 := by
    have := (((contDiffAt_turnMap (r := r) (h := h) (lam := lam) hm (q := (y, 0)) hy).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc' (by simp [hc])
    rwa [hd] at this
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ
  have h21 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h22 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  simp only [Function.comp_def, turnMap, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    reCLM_apply, imCLM_apply, map_zero] at h1 h21 h22
  -- the base and the fibre along the line
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hb : HasDerivAt (fun s => (c s).1) d.1 0 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  have hv : HasDerivAt (fun s => (c s).2) d.2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  have hb0 : (c 0).1 = y := by simp [hc]
  have hv0 : (c 0).2 = 0 := by simp [hc]
  obtain ⟨a, hna⟩ : ∃ a, HasDerivAt (fun s => ‖(c s).1‖) a 0 :=
    ⟨_, (hb.differentiableAt.norm ℝ (by rwa [hb0])).hasDerivAt⟩
  set u := Real.log (‖y‖ / m) with hu
  have hlog : HasDerivAt (fun s => Real.log (‖(c s).1‖ / m)) (a / ‖y‖) 0 := by
    convert (hna.div_const m).log (by rw [hb0]; exact div_ne_zero hy' hm.ne') using 1
    rw [hb0, div_div_div_cancel_right₀ hm.ne']
  have hcomp : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt
      (fun s => f (Real.log (‖(c s).1‖ / m))) (deriv f u * (a / ‖y‖)) 0 := fun {f} hf =>
    ((hf.differentiable (by simp) u).hasDerivAt).comp_of_eq (0 : ℝ) hlog (by rw [hb0])
  set κ : ℂ := ((turnShare u * r + (1 - turnShare u) * lam : ℝ) : ℂ) *
    exp ((Real.pi * (1 - turnShare u) : ℝ) * I) with hκdef
  have hκ : κ ≠ 0 := by
    obtain ⟨t0, t1⟩ := turnShare_mem u
    refine mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ?_)) (exp_ne_zero _)
    rcases t0.eq_or_lt with e | e
    · rw [← e]; simpa using hlam
    · exact add_pos_of_pos_of_nonneg (mul_pos e hr) (mul_nonneg (by linarith) hlam.le)
  -- the fibre vanishes at the start
  have hW : HasDerivAt (fun s => turnFibre r lam (Real.log (‖(c s).1‖ / m)) (c s).2)
      (κ * d.2) 0 := by
    have hτ := hcomp contDiff_turnShare
    have hk := (((hτ.mul_const r).add ((hτ.const_sub 1).mul_const lam)).ofReal_comp.mul
      (((hτ.const_sub 1).const_mul Real.pi).ofReal_comp.mul_const I).cexp).mul hv
    refine hk.congr_deriv ?_
    simp [hv0, hb0, hκdef, hu]
  set X := (κ * d.2).re
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hW
  have him := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hW
  simp only [Function.comp_def, reCLM_apply, imCLM_apply] at hre him
  have hW0 : turnFibre r lam (Real.log (‖(c 0).1‖ / m)) (c 0).2 = 0 := by simp [turnFibre, hv0]
  have eY : (κ * d.2).im = 0 := him.unique h22
  have eH : deriv (turnHeight h) u * (a / ‖y‖) + deriv turnLog u * X = 0 := by
    refine (((hcomp (contDiff_turnHeight h)).add
      ((hcomp (contDiff_infty_iff_deriv.1 contDiff_turnLog).2).mul hre)).congr_deriv ?_).unique h21
    rw [hW0, hb0]
    simp [hu, X]
  set R := r * m * Real.exp (turnLog u) with hR
  have hnum : HasDerivAt (fun s => r * m * Real.exp (turnLog (Real.log (‖(c s).1‖ / m))) -
      deriv (turnHeight h) (Real.log (‖(c s).1‖ / m)) *
        (turnFibre r lam (Real.log (‖(c s).1‖ / m)) (c s).2).re)
      (R * (deriv turnLog u * (a / ‖y‖)) - deriv (turnHeight h) u * X) 0 := by
    refine ((((hcomp contDiff_turnLog).exp).const_mul (r * m)).sub
      ((hcomp (contDiff_infty_iff_deriv.1 (contDiff_turnHeight h)).2).mul hre)).congr_deriv ?_
    rw [hW0, hb0]
    simp [hR, hu, X, mul_assoc]
  set A := R * (deriv turnLog u * (a / ‖y‖)) - deriv (turnHeight h) u * X
  have hg := hnum.div hna (by rw [hb0]; exact hy')
  have e1 := ((hg.smul hb).unique h1)
  simp only [Pi.div_apply, hb0, hv0, ← hu, zero_re, mul_zero, sub_zero, ← hR,
    show turnFibre r lam u 0 = 0 by simp [turnFibre]] at e1
  have hRy : R / ‖y‖ ≠ 0 := div_ne_zero (by positivity) hy'
  -- the base moves radially
  obtain ⟨t, ht⟩ : ∃ t : ℝ, d.1 = t • y := by
    refine ⟨-((A * ‖y‖ - R * a) / ‖y‖ ^ 2) / (R / ‖y‖), ?_⟩
    rw [div_eq_inv_mul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e1, smul_smul,
      inv_mul_cancel₀ hRy, one_smul]
  have hat : a = t * ‖y‖ := by
    have hs : HasDerivAt (fun s : ℝ => (1 + s * t) * ‖y‖) (t * ‖y‖) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const t).const_add 1).mul_const ‖y‖
    refine hna.unique (hs.congr_of_eventuallyEq ?_)
    filter_upwards [(by fun_prop : Continuous fun s : ℝ => 1 + s * t).tendsto' 0 1 (by simp)
      |>.eventually_const_lt zero_lt_one] with s hs'
    rw [show (c s).1 = (1 + s * t) • y by simp [hc, ht, add_smul, mul_assoc], norm_smul,
      Real.norm_of_nonneg hs'.le]
  rw [ht, smul_smul, ← add_smul, smul_eq_zero, or_iff_left hy] at e1
  have hA : A = 0 := by
    rw [hat] at e1
    field_simp at e1
    linarith
  have hkey : (t = 0) ∧ X = 0 := by
    have ha' : a / ‖y‖ = t := by rw [hat]; exact mul_div_cancel_right₀ t hy'
    simp only [A, ha'] at hA eH
    have hdet := sq_deriv_turnLog_add_sq_deriv_turnHeight_pos hh (show 0 < R by positivity) u
    constructor
    · refine (mul_eq_zero.1 (?_ : t * (R * deriv turnLog u ^ 2 +
        deriv (turnHeight h) u ^ 2) = 0)).resolve_right hdet.ne'
      linear_combination deriv turnLog u * hA + deriv (turnHeight h) u * eH
    · refine (mul_eq_zero.1 (?_ : X * (R * deriv turnLog u ^ 2 +
        deriv (turnHeight h) u ^ 2) = 0)).resolve_right hdet.ne'
      linear_combination R * deriv turnLog u * eH - deriv (turnHeight h) u * hA
  refine Prod.ext ?_ ?_
  · simp [ht, hkey.1]
  · exact (mul_eq_zero.1 (Complex.ext hkey.2 eY : κ * d.2 = 0)).resolve_left hκ

/-- The core of the tube. -/
theorem turnMap_zero (y : ℂ) :
    turnMap r h m lam (y, 0) =
      ((r * m * Real.exp (turnLog (Real.log (‖y‖ / m))) / ‖y‖) • y,
        (turnHeight h (Real.log (‖y‖ / m)) : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [turnMap, turnFibre]

/-- The height stays between the sheets. -/
theorem turnHeight_mem (hh : 0 ≤ h) (u : ℝ) : turnHeight h u ∈ Icc 0 h := by
  obtain ⟨h0, h1⟩ := turnShare_mem u
  constructor <;> rw [turnHeight] <;> nlinarith

/-- Short of the outer end the tube is above the lower sheet. -/
theorem turnHeight_pos (hh : 0 < h) (hu : u < 1) : 0 < turnHeight h u :=
  mul_pos hh (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith)))

/-- Past the inner end the tube is below the upper sheet. -/
theorem turnHeight_lt (hh : 0 < h) (hu : -1 < u) : turnHeight h u < h := by
  refine mul_lt_of_lt_one_right hh (sub_lt_self _ ?_)
  exact Real.smoothTransition.pos_of_pos (by linarith)

/-- The core is embedded. -/
theorem turnMap_zero_inj (hr : 0 < r) (hh : 0 < h) (hm : 0 < m) {y y' : ℂ} (hy : y ≠ 0)
    (hy' : y' ≠ 0) (he : turnMap r h m lam (y, 0) = turnMap r h m lam (y', 0)) : y = y' := by
  rw [turnMap_zero, turnMap_zero] at he
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  set u := Real.log (‖y‖ / m) with hu
  set u' := Real.log (‖y'‖ / m) with hu'
  have hn := norm_pos_iff.2 hy
  have hn' := norm_pos_iff.2 hy'
  have hφ : turnLog u = turnLog u' := by
    have := congrArg norm he1
    simp only [norm_smul, Real.norm_eq_abs] at this
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne',
      div_mul_cancel₀ _ hn'.ne'] at this
    exact Real.exp_injective (mul_left_cancel₀ (mul_pos hr hm).ne' this)
  have hτ : turnShare u = turnShare u' := by
    have h2 := mul_left_cancel₀ hh.ne' (ofReal_injective he2 :
      h * (1 - turnShare u) = h * (1 - turnShare u'))
    linarith
  have hside : ∀ a b : ℝ, turnShare a = turnShare b → 0 < a → 0 ≤ b := fun a b hab ha => by
    by_contra hb
    have h1 := half_lt_turnShare ha
    have h2 := half_lt_turnShare (u := -b) (by linarith [not_le.1 hb])
    rw [turnShare_neg] at h2
    linarith
  have huu : u = u' := by
    have hge : ∀ a b : ℝ, turnLog a = turnLog b → turnShare a = turnShare b → 0 ≤ a → a = b := by
      intro a b hl hs ha
      rcases le_or_gt 0 b with hb | hb
      · exact strictMonoOn_turnLog.injOn ha hb hl
      rcases ha.eq_or_lt with rfl | ha'
      · have := strictMonoOn_turnLog (mem_Ici.2 le_rfl) (mem_Ici.2 (neg_nonneg.2 hb.le))
          (neg_pos.2 hb)
        rw [turnLog_neg] at this
        exact absurd hl this.ne
      · exact absurd (hside a b hs ha') hb.not_ge
    rcases le_total 0 u with hp | hp
    · exact hge u u' hφ hτ hp
    · refine neg_injective (hge (-u) (-u') ?_ ?_ (neg_nonneg.2 hp))
      · rw [turnLog_neg, turnLog_neg, hφ]
      · rw [turnShare_neg, turnShare_neg, hτ]
  have hnn : ‖y‖ = ‖y'‖ := by
    have := Real.log_injOn_pos (mem_Ioi.2 (div_pos hn hm)) (mem_Ioi.2 (div_pos hn' hm)) huu
    field_simp at this
    exact this
  rw [← huu, ← hnn] at he1
  exact (smul_right_injective ℂ (div_ne_zero (by positivity) hn.ne')) he1

/-- The radius of the core between the inner end and the radius `s₀`. -/
theorem norm_turnMap_zero_le (hr : 0 < r) (hm : 0 < m) {y : ℂ} (hy0 : y ≠ 0)
    (hy : m / Real.exp 1 ≤ ‖y‖) :
    ‖(turnMap r h m lam (y, 0)).1‖ ≤ r * max (m * Real.exp 1) ‖y‖ := by
  have hn := norm_pos_iff.2 hy0
  rw [turnMap_zero, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne',
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  set u := Real.log (‖y‖ / m) with hu
  have hlow : -1 ≤ u := by
    rw [hu, Real.le_log_iff_exp_le (div_pos hn hm), le_div_iff₀ hm, Real.exp_neg, inv_mul_eq_div]
    exact hy
  rcases le_total u 1 with h1 | h1
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((turnLog_le_abs u).trans
      (abs_le.2 ⟨hlow, h1⟩))) hm.le).trans (le_max_left _ _)
  · rw [turnLog_of_one_le h1, hu, Real.exp_log (div_pos hn hm), mul_div_cancel₀ _ hm.ne']
    exact le_max_right _ _

end DiscEmbedding
