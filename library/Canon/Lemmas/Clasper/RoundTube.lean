/-
The round solid torus in `ℝ × ℂ`, and the same solid torus with its two angles exchanged off a
prescribed core.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The round solid torus

The round solid torus in `ℝ × ℂ` is the set of the points at distance at most `1` from the
horizontal circle of radius `2` about the vertical axis.  This file gives its parametrisation by
`(s, w)`, with `s` an angle along the core and `w` the coordinate of a meridian disc, and a second
family of maps on the same parameters, which off `w = 0` is the round solid torus with the angle
along the core and the angle around it exchanged.  They serve as models of the solid tori of a
surgery that are independent of the definition of surgery.

## Main definitions

* `Clasper.roundTube`: the map `(s, w) ↦ (-Im w, (2 + Re w) e^{is})`.
* `Clasper.exchangedTube c`: the map that is `(t, r e^{iφ}) ↦ roundTube (-φ, r e^{it})` for
  `r > 0` and `(t, 0) ↦ c t` on the core.

## Main results

* `Clasper.contDiff_roundTube`, `Clasper.preservesAt_roundTube`: the parametrisation is smooth,
  and it preserves the standard orientation where `‖w‖ < 1`.
* `Clasper.roundTube_eq_iff`, `Clasper.roundTube_inj`: it is injective where `‖w‖ < 2`, up to the
  period of `s`.
* `Clasper.exchangedTube_mul_exp`, `Clasper.exchangedTube_zero`: the values of the exchanged
  solid torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The round solid torus, parametrised by `(s, w)` with `s` modulo `2π`: the point at height
`-Im w` over the point of the plane at distance `2 + Re w` from the origin in the direction
`e^{is}`.  Its core `w = 0` is the horizontal circle of radius `2`. -/
def roundTube (p : ℝ × ℂ) : ℝ × ℂ :=
  (-p.2.im, ((2 + p.2.re : ℝ) : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))

/-- The parametrisation of the round solid torus is smooth. -/
theorem contDiff_roundTube : ContDiff ℝ ∞ roundTube := by
  unfold roundTube
  refine ContDiff.prodMk (Complex.imCLM.contDiff.comp contDiff_snd).neg (ContDiff.mul ?_ ?_)
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd))
  · exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- The Jacobian determinant of the parametrisation of the round solid torus at `(s, w)` is
`2 + Re w`. -/
theorem det_fderiv_roundTube (p : ℝ × ℂ) : (fderiv ℝ roundTube p).det = 2 + p.2.re := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have him := (Complex.imCLM.hasFDerivAt.comp p h2).neg
  have hre := (Complex.reCLM.hasFDerivAt.comp p h2).const_add 2
  have hρ := Complex.ofRealCLM.hasFDerivAt.comp p hre
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp p h1).mul_const Complex.I).cexp
  have h := him.prodMk (hρ.mul hexp)
  have hst : HasFDerivAt roundTube _ p := h
  rw [hst.fderiv]
  have hcs : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (2 + p.2.re) * hcs

/-- The parametrisation of the round solid torus preserves the standard orientation of `ℝ × ℂ`
on the open solid torus `‖w‖ < 1`. -/
theorem preservesAt_roundTube {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      roundTube p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_roundTube]
  have h := (abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp.le)).1
  linarith

/-- Two points `(s, w)` with `‖w‖ < 2` have the same image under the parametrisation of the round
solid torus exactly when they have the same `w` and their angles `s` agree modulo `2π`. -/
theorem roundTube_eq_iff {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 2) (hq' : ‖q'.2‖ < 2) :
    roundTube q = roundTube q' ↔
      q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  constructor
  · intro h
    have hρ : 0 < 2 + q.2.re := by
      linarith [(abs_lt.1 ((Complex.abs_re_le_norm q.2).trans_lt hq)).1]
    have hρ' : 0 < 2 + q'.2.re := by
      linarith [(abs_lt.1 ((Complex.abs_re_le_norm q'.2).trans_lt hq')).1]
    have h1 : -q.2.im = -q'.2.im := congrArg Prod.fst h
    have h2 : ((2 + q.2.re : ℝ) : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) =
        ((2 + q'.2.re : ℝ) : ℂ) * Complex.exp ((q'.1 : ℂ) * Complex.I) := congrArg Prod.snd h
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg hρ'.le] at h3
    rw [h3] at h2
    exact ⟨Complex.ext (by linarith) (by linarith),
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ'.ne') h2⟩
  · rintro ⟨h1, h2⟩
    unfold roundTube
    rw [h1, h2]

/-- The parametrisation of the round solid torus is injective on the open solid torus
`‖w‖ < 1`, up to the period `2π` of its first variable. -/
theorem roundTube_inj {q q' : ℝ × ℂ} (hq : ‖q.2‖ < 1) (hq' : ‖q'.2‖ < 1)
    (h : roundTube q = roundTube q') :
    q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
  (roundTube_eq_iff (hq.trans one_lt_two) (hq'.trans one_lt_two)).1 h

/-- The round solid torus with its two angles exchanged off the core: the map that carries
`(t, r e^{iφ})`, for `r > 0`, to the point `roundTube (-φ, r e^{it})`, and `(t, 0)` to the point
`c t` of a prescribed curve `c`.  Its parallels `t ↦ (t, w)` are meridians of the round solid
torus and its meridians are parallels, reversed. -/
def exchangedTube (c : ℝ → ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  if p.2 = 0 then c p.1
  else roundTube (-Complex.arg p.2, (‖p.2‖ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))

/-- On `w = 0` the exchanged solid torus is the prescribed curve. -/
theorem exchangedTube_zero (c : ℝ → ℝ × ℂ) (t : ℝ) : exchangedTube c (t, 0) = c t :=
  if_pos rfl

/-- Off `w = 0` the exchanged solid torus is the round solid torus with the two angles
exchanged. -/
theorem exchangedTube_mul_exp (c : ℝ → ℝ × ℂ) {r : ℝ} (hr : 0 < r) (t φ : ℝ) :
    exchangedTube c (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      roundTube (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  have hne : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have harg : Complex.exp ((Complex.arg ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : ℂ) *
      Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    rw [hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  have hneg : ∀ a : ℝ, Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((a : ℂ) * Complex.I))⁻¹ := fun a => by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  unfold exchangedTube
  rw [if_neg hne, hn]
  unfold roundTube
  simp only [hneg, harg]

end Clasper
