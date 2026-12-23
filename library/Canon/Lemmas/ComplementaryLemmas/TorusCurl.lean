/-
A closed curve on the torus that crosses itself once.
-/
import Canon.Lemmas.ComplementaryLemmas.AnnulusCurl

/-!
# A closed curve on the torus that crosses itself once

A small model for tests of notions on the diagrams of tangles. The curve `θ ↦ (θ², exp (i Im θ))`
on the torus passes through the point `(1, 1)` for `θ = 1` and for `θ = -1`, and meets itself
nowhere else. Its height is half the real part of `θ`.

## Main definitions

* `ComplementaryLemmas.TorusCurl.tangle`: the tangle over this curve, with vertical framing.
-/

open Set unitInterval Real
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.TorusCurl

open TorusCurves

theorem re_im_mem (θ : Circle) : |(θ : ℂ).re| ≤ 1 ∧ |(θ : ℂ).im| ≤ 1 :=
  ⟨(Complex.abs_re_le_norm _).trans_eq θ.norm_coe, (Complex.abs_im_le_norm _).trans_eq θ.norm_coe⟩

theorem height_mem (θ : Circle) (s : I) : (θ : ℂ).re / 2 + (s - 1 / 2) / 4 ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_le.1 (re_im_mem θ).1
  exact ⟨by linarith [s.2.1, h.1], by linarith [s.2.2, h.2]⟩

/-- The thickened curve. -/
def tube : C(Circle × I × I, (Circle × Circle) × Icc (-1 : ℝ) 1) where
  toFun x := ((x.1 * x.1, Circle.exp ((x.1 : ℂ).im + (x.2.2 - 1 / 2))),
    ⟨(x.1 : ℂ).re / 2 + (x.2.1 - 1 / 2) / 4, Ioo_subset_Icc_self (height_mem x.1 x.2.1)⟩)
  continuous_toFun := by fun_prop

theorem tube_injective : Function.Injective tube := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  have h5 : (θ : ℂ).re / 2 + (s - 1 / 2) / 4 = (θ' : ℂ).re / 2 + (s' - 1 / 2) / 4 :=
    congrArg Subtype.val h2
  have hi := abs_le.1 (re_im_mem θ).2
  have hi' := abs_le.1 (re_im_mem θ').2
  have h6 : (θ : ℂ).im + (u - 1 / 2) = (θ' : ℂ).im + (u' - 1 / 2) :=
    Circle.exp_injOn_Icc (a := -(3 / 2)) (b := 3 / 2) (by linarith [pi_gt_three])
      ⟨by linarith [u.2.1], by linarith [u.2.2]⟩ ⟨by linarith [u'.2.1], by linarith [u'.2.2]⟩ h4
  have h7 : (θ : ℂ) ^ 2 = (θ' : ℂ) ^ 2 := by
    rw [sq, sq]
    exact congrArg (fun z : Circle => (z : ℂ)) h3
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h8 | h8
  · obtain rfl : θ = θ' := Circle.coe_injective h8
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rfl
  · exfalso
    have hr : (θ : ℂ).re = -(θ' : ℂ).re := by rw [h8, Complex.neg_re]
    have hm : (θ : ℂ).im = -(θ' : ℂ).im := by rw [h8, Complex.neg_im]
    have h9 := AnnulusPunctures.re_sq_add_im_sq θ
    have h10 : |(θ : ℂ).re| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [s.2.2, s'.2.1], by linarith [s.2.1, s'.2.2]⟩
    have h11 : |(θ : ℂ).im| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith [u.2.2, u'.2.1], by linarith [u.2.1, u'.2.2]⟩
    rw [← sq_abs (θ : ℂ).re, ← sq_abs (θ : ℂ).im] at h9
    nlinarith [abs_nonneg (θ : ℂ).re, abs_nonneg (θ : ℂ).im]

/-- The tangle over the curve, with vertical framing. -/
def tangle : torus.Tangle where
  link := ⟨Unit, fun _ => tube, fun p q h => Prod.ext rfl (tube_injective h)⟩
  κ := Empty
  arc := Empty.elim
  injective p := p.1.elim
  disjoint _ _ a := a.elim
  link_mem k x := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior (height_mem x.1 x.2.1)⟩
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim

/-- The shadow of the core of the curve. -/
def shadow (θ : Circle) : Circle × Circle := (θ * θ, Circle.exp (θ : ℂ).im)

theorem coreProjection_tangle : ⇑(tangle.link.coreProjection ()) = shadow :=
  funext fun θ => Prod.ext rfl (congrArg Circle.exp
    (show (θ : ℂ).im + (1 / 2 - 1 / 2) = (θ : ℂ).im by ring))

theorem contMDiff_shadow : ContMDiff (𝓡 1) torusModel ∞ shadow :=
  (contMDiff_id.mul contMDiff_id).prodMk (contMDiff_circleExp.comp
    (Complex.imCLM.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe))

/-- The differential of the shadow of the curve. -/
def dshadow (θ : Circle) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  mfderiv (𝓡 1) torusModel shadow θ

/-- The derivative of a curve on the circle given by its angle. -/
theorem hasMFDerivAt_exp {φ : ℝ → ℝ} {φ' x : ℝ} (h : HasDerivAt φ φ' x) :
    HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun x => Circle.exp (φ x)) x
      ((AnnulusCurl.dexp (φ x)).comp (ContinuousLinearMap.toSpanSingleton ℝ φ')) :=
  ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
    h.hasFDerivAt.hasMFDerivAt

theorem dshadow_spin (x : ℝ) : dshadow (Circle.exp x) (AnnulusCurl.spin x) =
    ((2 : ℝ) • AnnulusCurl.spin (2 * x), cos x • AnnulusCurl.spin (sin x)) := by
  have h1 := (hasMFDerivAt_exp ((hasDerivAt_id x).const_mul 2)).prodMk
    (hasMFDerivAt_exp (hasDerivAt_sin x))
  have h2 : HasMFDerivAt 𝓘(ℝ) torusModel (shadow ∘ Circle.exp) x
      ((dshadow (Circle.exp x)).comp (AnnulusCurl.dexp x)) :=
    ((contMDiff_shadow.mdifferentiable (by simp)) _).hasMFDerivAt.comp x
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 : shadow ∘ Circle.exp = fun x => (Circle.exp (2 * id x), Circle.exp (sin x)) :=
    funext fun x => Prod.ext
      ((Circle.exp_add x x).symm.trans (congrArg Circle.exp (two_mul x).symm))
      (congrArg Circle.exp (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]))
  rw [h3] at h2
  have h4 : (dshadow (Circle.exp x)).comp (AnnulusCurl.dexp x) =
      ((AnnulusCurl.dexp (2 * x)).comp (ContinuousLinearMap.toSpanSingleton ℝ (2 * 1))).prod
        ((AnnulusCurl.dexp (sin x)).comp (ContinuousLinearMap.toSpanSingleton ℝ (cos x))) :=
    hasMFDerivAt_unique h2 h1
  have h5 := congrArg (fun L => L (1 : ℝ)) h4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h5
  refine h5.trans (Prod.ext ?_ ?_)
  · change AnnulusCurl.dexp (2 * x) (2 * 1) = (2 : ℝ) • AnnulusCurl.dexp (2 * x) 1
    rw [← map_smul, smul_eq_mul]
  · change AnnulusCurl.dexp (sin x) (cos x) = cos x • AnnulusCurl.dexp (sin x) 1
    rw [← map_smul, smul_eq_mul, mul_one]

/-- The tangent line of the shadow of the curve. -/
theorem range_mfderiv_shadow (x : ℝ) : (mfderiv (𝓡 1) torusModel shadow (Circle.exp x)).range =
    Submodule.span ℝ {((2 : ℝ) • AnnulusCurl.spin (2 * x), cos x • AnnulusCurl.spin (sin x))} := by
  have h := SquareFan.range_eq_span (AnnulusCurl.spin_ne_zero x) (dshadow (Circle.exp x))
  rw [dshadow_spin] at h
  exact h

theorem sq_eq_of_shadow_eq {θ θ' : Circle} (h : shadow θ = shadow θ') :
    (θ : ℂ) ^ 2 = (θ' : ℂ) ^ 2 := by
  rw [sq, sq]
  exact congrArg (fun p : Circle × Circle => (p.1 : ℂ)) h

/-- The curve passes at most twice through a point. -/
theorem eq_or_eq {θ θ' φ : Circle} (hne : θ ≠ θ') (h : shadow θ = shadow θ')
    (h' : shadow φ = shadow θ) : φ = θ ∨ φ = θ' := by
  have h1 := (sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_shadow_eq h)).resolve_left
    fun h => hne (Circle.coe_injective h)
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_shadow_eq h')).imp
    (fun h => Circle.coe_injective h) fun h => Circle.coe_injective ?_
  rw [h, h1, neg_neg]

/-- The curve crosses itself only for the angles `0` and `π`. -/
theorem eq_or_of_shadow_eq {θ θ' : Circle} (h : shadow θ = shadow θ') :
    θ = θ' ∨ (θ = Circle.exp 0 ∧ θ' = Circle.exp π) ∨ (θ = Circle.exp π ∧ θ' = Circle.exp 0) := by
  have h3 : (θ : ℂ).im = (θ' : ℂ).im :=
    Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [pi_gt_three])
      (abs_le.1 (re_im_mem θ).2) (abs_le.1 (re_im_mem θ').2) (Prod.mk.inj h).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_shadow_eq h) with h5 | h5
  · exact Or.inl (Circle.coe_injective h5)
  have hr : (θ : ℂ).re = -(θ' : ℂ).re := by rw [h5, Complex.neg_re]
  have hm : (θ : ℂ).im = -(θ' : ℂ).im := by rw [h5, Complex.neg_im]
  have h0 : (θ : ℂ).im = 0 := by linarith
  have h0' : (θ' : ℂ).im = 0 := by linarith
  have h6 := AnnulusPunctures.re_sq_add_im_sq θ
  rw [h0, zero_pow two_ne_zero, add_zero] at h6
  have h7 : (Circle.exp 0 : ℂ).re = 1 ∧ (Circle.exp 0 : ℂ).im = 0 := by simp
  have h8 : (Circle.exp π : ℂ).re = -1 ∧ (Circle.exp π : ℂ).im = 0 := by simp
  rcases sq_eq_one_iff.1 h6 with h6 | h6
  · exact Or.inr (Or.inl ⟨AnnulusPunctures.circle_ext (by linarith) (by linarith),
      AnnulusPunctures.circle_ext (by linarith) (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨AnnulusPunctures.circle_ext (by linarith) (by linarith),
      AnnulusPunctures.circle_ext (by linarith) (by linarith)⟩)

/-- The curve passes twice through the point `(1, 1)`. -/
theorem shadow_exp_pi : shadow (Circle.exp 0) = shadow (Circle.exp π) := by
  refine Prod.ext ?_ (congrArg Circle.exp (by simp))
  change Circle.exp 0 * Circle.exp 0 = Circle.exp π * Circle.exp π
  rw [← Circle.exp_add, ← Circle.exp_add, ← two_mul, ← two_mul, mul_zero, Circle.exp_zero,
    Circle.exp_two_pi]

/-- At its double point the curve crosses itself transversally. -/
theorem crossing {θ θ' : Circle} (hne : θ ≠ θ') (h : shadow θ = shadow θ') :
    Disjoint (mfderiv (𝓡 1) torusModel shadow θ).range
      (mfderiv (𝓡 1) torusModel shadow θ').range := by
  have h1 := range_mfderiv_shadow 0
  have h2 := range_mfderiv_shadow π
  rw [mul_zero, sin_zero, cos_zero] at h1
  rw [sin_pi, cos_pi, AnnulusCurl.spin_eq (Circle.exp_two_pi.trans Circle.exp_zero.symm)] at h2
  have h3 := SquareFan.disjoint_span (AnnulusCurl.spin_ne_zero 0) (AnnulusCurl.spin_ne_zero 0)
    (a := 2) (b := 1) (c := 2) (d := -1) (by norm_num)
  have h4 := Disjoint.mono h1.le h2.le h3
  rcases (eq_or_of_shadow_eq h).resolve_left hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h4
  · exact h4.symm

end ComplementaryLemmas.TorusCurl
