/-
A diffeomorphism of an open square onto the plane which is the identity near the centre.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stretching a square onto the plane

The function `t + e (t - 1) / (L - t) - e (-t - 1) / (L + t)`, with `e = exp (-1 / ·)` on the
positive numbers, maps `(-L, L)` onto the line, has derivative at least one and is the identity
on `[-1, 1]`.  In both coordinates it maps the open square of side `2 L` onto the plane.

## Main definitions

* `FloerAnalysis.Stab.halfSide`: `L = 4 π`.
* `FloerAnalysis.Stab.stretchPlane`: the diffeomorphism of the square onto the plane.
-/

open Set Metric Topology
open scoped Real ContDiff Manifold

noncomputable section

namespace FloerAnalysis.Stab

/-- Half the side of the square. -/
def halfSide : ℝ := 4 * π

/-- The square is larger than the interval on which nothing moves. -/
theorem two_lt_halfSide : 2 < halfSide := by
  rw [halfSide]
  linarith [Real.pi_gt_three]

/-- The summand that blows up at the right end. -/
def stretchTerm (t : ℝ) : ℝ := expNegInvGlue (t - 1) / (halfSide - t)

/-- The stretching function. -/
def stretchFun (t : ℝ) : ℝ := t + stretchTerm t - stretchTerm (-t)

/-- A summand has nonnegative derivative before the right end, and is smooth there. -/
theorem stretchTerm_deriv {t : ℝ} (ht : t < halfSide) :
    ContDiffAt ℝ ∞ stretchTerm t ∧ ∃ a, 0 ≤ a ∧ HasDerivAt stretchTerm a t := by
  have hd : HasDerivAt (fun t => expNegInvGlue (t - 1)) (deriv expNegInvGlue (t - 1)) t := by
    exact (((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero
      (t - 1)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const 1)).congr_deriv (mul_one _)
  refine ⟨(expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.div
    (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 ht.ne'), _, ?_,
    hd.div ((hasDerivAt_id t).const_sub halfSide) (sub_ne_zero.2 ht.ne')⟩
  have h1 : 0 ≤ deriv expNegInvGlue (t - 1) := expNegInvGlue.monotone.deriv_nonneg
  have h2 := expNegInvGlue.nonneg (t - 1)
  simp only [mul_neg, mul_one, sub_neg_eq_add]
  have h3 : 0 ≤ deriv expNegInvGlue (t - 1) * (halfSide - t) := mul_nonneg h1 (by linarith)
  positivity

/-- The stretching function is smooth with derivative at least one. -/
theorem stretchFun_deriv {t : ℝ} (ht : t ∈ Ioo (-halfSide) halfSide) :
    ContDiffAt ℝ ∞ stretchFun t ∧ ∃ a, 1 ≤ a ∧ HasDerivAt stretchFun a t := by
  obtain ⟨h1, a, ha, hda⟩ := stretchTerm_deriv ht.2
  obtain ⟨h2, b, hb, hdb⟩ := stretchTerm_deriv (t := -t) (by linarith [ht.1])
  refine ⟨(contDiffAt_id.add h1).sub (h2.comp t contDiffAt_id.neg), 1 + a - b * -1, by linarith,
    ((hasDerivAt_id t).add hda).sub (hdb.comp t (hasDerivAt_neg t))⟩

/-- The stretching function is continuous on the interval. -/
theorem continuousOn_stretchFun : ContinuousOn stretchFun (Ioo (-halfSide) halfSide) :=
  fun _ ht => (stretchFun_deriv ht).1.continuousAt.continuousWithinAt

/-- The stretching function is strictly increasing. -/
theorem strictMonoOn_stretchFun : StrictMonoOn stretchFun (Ioo (-halfSide) halfSide) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuousOn_stretchFun fun t ht => ?_
  obtain ⟨-, a, ha, hda⟩ := stretchFun_deriv (interior_subset ht)
  rw [hda.deriv]
  linarith

/-- The stretching function is the identity near the centre. -/
theorem stretchFun_eq_self {t : ℝ} (ht : |t| ≤ 1) : stretchFun t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp [stretchFun, stretchTerm, expNegInvGlue.zero_of_nonpos (show t - 1 ≤ 0 by linarith),
    expNegInvGlue.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

/-- The stretching function is odd. -/
theorem stretchFun_neg (t : ℝ) : stretchFun (-t) = -stretchFun t := by
  simp only [stretchFun, neg_neg]
  ring

/-- The stretching function takes every value. -/
theorem exists_stretchFun_eq (y : ℝ) :
    ∃ t ∈ Ioo (-halfSide) halfSide, stretchFun t = y := by
  have hL := two_lt_halfSide
  have he : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  -- near the right end the function exceeds `|y|`
  set ε := min (halfSide - 2) (expNegInvGlue 1 / (|y| + 1)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hεL : ε ≤ halfSide - 2 := min_le_left _ _
  have hbig : |y| ≤ stretchFun (halfSide - ε) := by
    have h0 : stretchTerm (-(halfSide - ε)) = 0 := by
      simp [stretchTerm, expNegInvGlue.zero_of_nonpos
        (show ε - halfSide - 1 ≤ 0 by linarith)]
    have h1 : expNegInvGlue 1 ≤ expNegInvGlue (halfSide - ε - 1) :=
      expNegInvGlue.monotone (by linarith)
    have h2 : |y| + 1 ≤ expNegInvGlue 1 / ε := by
      rw [le_div_iff₀ hε0, mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have h3 : expNegInvGlue 1 / ε ≤ stretchTerm (halfSide - ε) := by
      rw [stretchTerm, sub_sub_cancel]
      gcongr
    rw [stretchFun, h0, sub_zero]
    linarith
  have hsub : Icc (-(halfSide - ε)) (halfSide - ε) ⊆ Ioo (-halfSide) halfSide := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by linarith)
    (continuousOn_stretchFun.mono hsub)
    (show y ∈ Icc (stretchFun (-(halfSide - ε))) (stretchFun (halfSide - ε)) from
      ⟨by rw [stretchFun_neg]; linarith [neg_abs_le y], (le_abs_self y).trans hbig⟩)
  exact ⟨t, hsub ht, hty⟩

/-- The inverse of the stretching function is continuous. -/
theorem continuous_choose_stretchFun_eq :
    Continuous fun y => (exists_stretchFun_eq y).choose := by
  set g : ℝ → Ioo (-halfSide) halfSide :=
    fun y => ⟨_, (exists_stretchFun_eq y).choose_spec.1⟩ with hg
  have hval : ∀ y, stretchFun (g y : ℝ) = y := fun y => (exists_stretchFun_eq y).choose_spec.2
  have hmono : Monotone g := fun x y hxy =>
    (strictMonoOn_stretchFun.le_iff_le (g x).2 (g y).2).1 (by rwa [hval, hval])
  have hsurj : Function.Surjective g := fun t => ⟨stretchFun t, Subtype.ext
    (strictMonoOn_stretchFun.injOn (g (stretchFun t)).2 t.2 (hval _))⟩
  exact continuous_subtype_val.comp (hmono.continuous_of_surjective hsurj)

/-- The stretching function as a partial homeomorphism onto the line. -/
def stretchLine : OpenPartialHomeomorph ℝ ℝ where
  toFun := stretchFun
  invFun y := (exists_stretchFun_eq y).choose
  source := Ioo (-halfSide) halfSide
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := (exists_stretchFun_eq y).choose_spec.1
  left_inv' _ ht := strictMonoOn_stretchFun.injOn (exists_stretchFun_eq _).choose_spec.1 ht
    (exists_stretchFun_eq _).choose_spec.2
  right_inv' y _ := (exists_stretchFun_eq y).choose_spec.2
  open_source := isOpen_Ioo
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_stretchFun
  continuousOn_invFun := continuous_choose_stretchFun_eq.continuousOn

/-- The inverse of the stretching function is smooth with positive derivative. -/
theorem stretchLine_symm_deriv (y : ℝ) :
    ContDiffAt ℝ ∞ stretchLine.symm y ∧ ∃ b, 0 < b ∧ HasDerivAt stretchLine.symm b y := by
  have hy : y ∈ stretchLine.target := mem_univ y
  obtain ⟨hc, a, ha, hda⟩ := stretchFun_deriv (stretchLine.map_target hy)
  exact ⟨stretchLine.contDiffAt_symm_deriv (by linarith : a ≠ 0) hy hda hc, a⁻¹, by positivity,
    stretchLine.hasDerivAt_symm hy (by linarith : a ≠ 0) hda⟩

/-- The diffeomorphism of the open square onto the plane. -/
def stretchPlane : OpenPartialHomeomorph ℂ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (stretchLine.prod stretchLine)).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph

/-- The domain is the square. -/
theorem mem_stretchPlane_source {w : ℂ} :
    w ∈ stretchPlane.source ↔ |w.re| < halfSide ∧ |w.im| < halfSide := by
  simp [stretchPlane, stretchLine, abs_lt]

/-- The image is the plane. -/
theorem stretchPlane_target : stretchPlane.target = univ := by
  simp [stretchPlane, stretchLine]

/-- The diffeomorphism in coordinates. -/
theorem stretchPlane_apply (w : ℂ) :
    stretchPlane w = ⟨stretchFun w.re, stretchFun w.im⟩ :=
  rfl

/-- The inverse in coordinates. -/
theorem stretchPlane_symm_apply (w : ℂ) :
    stretchPlane.symm w = ⟨stretchLine.symm w.re, stretchLine.symm w.im⟩ :=
  rfl

/-- Near the centre nothing moves. -/
theorem stretchPlane_eq_self {w : ℂ} (hw : ‖w‖ ≤ 1) :
    w ∈ stretchPlane.source ∧ stretchPlane w = w ∧ stretchPlane.symm w = w := by
  have hre := (Complex.abs_re_le_norm w).trans hw
  have him := (Complex.abs_im_le_norm w).trans hw
  have hmem : w ∈ stretchPlane.source :=
    mem_stretchPlane_source.2 ⟨by linarith [two_lt_halfSide], by linarith [two_lt_halfSide]⟩
  have heq : stretchPlane w = w := by
    rw [stretchPlane_apply, stretchFun_eq_self hre, stretchFun_eq_self him]
  exact ⟨hmem, heq, by conv_lhs => rw [← heq, stretchPlane.left_inv hmem]⟩

/-- The diffeomorphism is smooth on the square. -/
theorem contDiffOn_stretchPlane : ContDiffOn ℝ ∞ stretchPlane stretchPlane.source := by
  intro w hw
  obtain ⟨hre, him⟩ := mem_stretchPlane_source.1 hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 := (stretchFun_deriv (abs_lt.1 hre)).1.comp w Complex.reCLM.contDiff.contDiffAt
  have h2 := (stretchFun_deriv (abs_lt.1 him)).1.comp w Complex.imCLM.contDiff.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w (h1.prodMk h2)

/-- The inverse is smooth and preserves the orientation. -/
theorem stretchPlane_symm_deriv (w : ℂ) :
    ContDiffAt ℝ ∞ stretchPlane.symm w ∧
      ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ HasFDerivAt stretchPlane.symm L w := by
  obtain ⟨hc₁, a, ha, hda⟩ := stretchLine_symm_deriv w.re
  obtain ⟨hc₂, b, hb, hdb⟩ := stretchLine_symm_deriv w.im
  refine ⟨Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    ((hc₁.comp w Complex.reCLM.contDiff.contDiffAt).prodMk
      (hc₂.comp w Complex.imCLM.contDiff.contDiffAt)),
    Complex.reCLM.smulRight (a : ℂ) + Complex.imCLM.smulRight ((b : ℂ) * Complex.I), ?_, ?_⟩
  · rw [det_reCLM_smulRight_add]
    simp [ha, hb]
  · have h1 : HasFDerivAt (fun z : ℂ => (stretchLine.symm z.re : ℂ))
        (Complex.reCLM.smulRight (a : ℂ)) w :=
      ((Complex.ofRealCLM.hasFDerivAt.comp w
        (hda.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt))).congr_fderiv (by ext z; simp)
    have h2 : HasFDerivAt (fun z : ℂ => (stretchLine.symm z.im : ℂ) * Complex.I)
        (Complex.imCLM.smulRight ((b : ℂ) * Complex.I)) w :=
      (((Complex.ofRealCLM.hasFDerivAt.comp w
        (hdb.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt))).mul_const Complex.I).congr_fderiv
          (by ext z; simp; ring)
    refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    rw [stretchPlane_symm_apply]
    apply Complex.ext <;> simp

end FloerAnalysis.Stab
