/-
Framed tangles with their tubes, as examples of surgery presentations.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.BottomArc
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingCoord
import Canon.Lemmas.Tangle.FramedExamples
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Framed tangles with tubes

The empty framed tangle, the half circle on the bottom face with its framing turned `n` times and
its tube, and the tube of framing zero around the round ring.

## Main definitions

* `FiniteTypeFoundations.emptyFramedTangle`: the box with nothing in it.
* `FiniteTypeFoundations.twistedArcTangle n`: the half circle with framing `n`.
* `FiniteTypeFoundations.arcTube n`, `FiniteTypeFoundations.ringTube`: the tubes.
* `FiniteTypeFoundations.ringGlue`: the solid torus inside the tube of the ring.
-/

open Set Topology Metric
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The framed tangle with no component, in the box of width and height `2`. -/
def emptyFramedTangle : FramedTangleB 0 0 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc i := i.elim0
  circle j := j.elim0
  arc_contDiff i := i.elim0
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero j := j.elim0
  arc_injective i := i.elim0
  circle_injective j := j.elim0
  arc_ne_circle i := i.elim0
  arc_mem_openBox i := i.elim0
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := i.elim0
  arc_one_mem i := i.elim0
  arcFrame i := i.elim0
  circleFrame j := j.elim0
  arcFrame_not_tangent i := i.elim0
  arcFrame_zero i := i.elim0
  arcFrame_one i := i.elim0
  arcFrame_contDiff i := i.elim0
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

/-- The half circle over the middle of the bottom face of the box, from right to left. -/
def halfCircleCurve (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + Real.cos (Real.pi * t) / 4, 0, Real.sin (Real.pi * t) / 4)

theorem hasDerivAt_halfCircleCurve (t : ℝ) :
    HasDerivAt halfCircleCurve
      (-(Real.sin (Real.pi * t) * Real.pi / 4), 0, Real.cos (Real.pi * t) * Real.pi / 4) t := by
  have h : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  exact ((((h.cos.div_const 4).const_add 1).congr_deriv (by ring)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk ((h.sin.div_const 4).congr_deriv (by ring))))

/-- The framing vectors which turn `n` times around the half circle. -/
def halfCircleFrame (n : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (2 * Real.pi * n * t) * Real.cos (Real.pi * t), -Real.cos (2 * Real.pi * n * t),
    Real.sin (2 * Real.pi * n * t) * Real.sin (Real.pi * t))

theorem halfCircleFrame_ne (n : ℤ) (t c : ℝ) :
    halfCircleFrame n t ≠ c • deriv halfCircleCurve t := by
  rw [(hasDerivAt_halfCircleCurve t).deriv]
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  simp only [halfCircleFrame, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, neg_eq_zero]
    at e1 e2 e3
  have hs : Real.sin (2 * Real.pi * n * t) = 0 := by
    linear_combination Real.cos (Real.pi * t) * e1 + Real.sin (Real.pi * t) * e3 -
      Real.sin (2 * Real.pi * n * t) * Real.sin_sq_add_cos_sq (Real.pi * t)
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * n * t)
  rw [hs, e2] at h
  norm_num at h

/-- The half circle with the framing `n`, as a framed tangle in the box of width and height `2`. -/
def twistedArcTangle (n : ℤ) : FramedTangleB 1 0 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc _ := halfCircleCurve
  circle j := j.elim0
  arc_contDiff _ := by unfold halfCircleCurve; fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ t _ e := by
    rw [(hasDerivAt_halfCircleCurve t).deriv] at e
    have h := Real.sin_sq_add_cos_sq (Real.pi * t)
    have e1 : Real.sin (Real.pi * t) = 0 := by simpa [Real.pi_ne_zero] using congrArg Prod.fst e
    have e2 : Real.cos (Real.pi * t) = 0 := by
      simpa [Real.pi_ne_zero] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    rw [e1, e2] at h
    norm_num at h
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' e := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have e1 : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') := by
      have := congrArg Prod.fst e
      simp only [halfCircleCurve] at this
      linarith
    have mem : ∀ s ∈ Icc (0 : ℝ) 1, Real.pi * s ∈ Icc 0 Real.pi := fun s hs =>
      ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (mem t ht) (mem t' ht') e1)
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox _ t ht := by
    have h1 := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
    have h2 := Real.sin_le_one (Real.pi * t)
    have h3 : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos ht.1) (mul_lt_of_lt_one_right Real.pi_pos ht.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [halfCircleCurve] <;> linarith
  circle_mem_openBox j := j.elim0
  arc_zero_mem _ := by simp [TangleB.endLines, halfCircleCurve]; norm_num
  arc_one_mem _ := by simp [TangleB.endLines, halfCircleCurve]; norm_num
  arcFrame _ := halfCircleFrame n
  circleFrame j := j.elim0
  arcFrame_not_tangent _ t _ c := halfCircleFrame_ne n t c
  arcFrame_zero _ := by simp [halfCircleFrame]
  arcFrame_one _ := by
    have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_periodic.int_mul n 0
    simp [halfCircleFrame, show 2 * Real.pi * n = (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi, hs]
  arcFrame_contDiff _ := by unfold halfCircleFrame; fun_prop
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

/-- The tube around the half circle in the cube, with the disc coordinate turned `n` times. -/
def arcTube (n : ℤ) (p : ℝ × ℂ) : Space :=
  let u := (Circle.exp (2 * Real.pi * n * p.1) : ℂ) * p.2
  !₂[(1 / 4 + u.im / 12) * Real.cos (Real.pi * p.1), -(u.re / 12),
    -1 + (1 / 4 + u.im / 12) * Real.sin (Real.pi * p.1)]

theorem contDiff_arcTube (n : ℤ) : ContDiff ℝ ∞ (arcTube n) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (Circle.exp (2 * Real.pi * n * p.1) : ℂ) * p.2 := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp.mul contDiff_snd
  have him := Complex.imCLM.contDiff.comp hu
  have hre := Complex.reCLM.contDiff.comp hu
  have hrad := contDiff_const (c := (1 / 4 : ℝ)).add (him.div_const 12)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact hrad.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  · exact (hre.div_const 12).neg
  · exact contDiff_const.add (hrad.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))

theorem arcTube_eq (n : ℤ) (t : unitInterval) (w : closedBall (0 : ℂ) 2) :
    arcTube n ((t : ℝ), (w : ℂ)) = bottomArcPoint (twistDisc n (t, w)) := by
  simp only [arcTube, bottomArcPoint, twistDisc, ContinuousMap.coe_mk]

/-- The tube follows the half circle. -/
theorem arcTube_core (n : ℤ) (t : ℝ) :
    arcTube n (t, 0) = !₂[Real.cos (Real.pi * t) / 4, 0, Real.sin (Real.pi * t) / 4 - 1] := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [arcTube] <;> ring

/-- The disc direction `1` of the tube is a twelfth of the framing. -/
theorem fderiv_arcTube (n : ℤ) (t : ℝ) :
    fderiv ℝ (arcTube n) (t, 0) (0, 1) =
      (1 / 12 : ℝ) • !₂[(halfCircleFrame n t).1, (halfCircleFrame n t).2.1,
        (halfCircleFrame n t).2.2] := by
  set d : Space := (1 / 12 : ℝ) • !₂[(halfCircleFrame n t).1, (halfCircleFrame n t).2.1,
    (halfCircleFrame n t).2.2]
  rw [← ((contDiff_arcTube n).differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv]
  have e : (fun s : ℝ => arcTube n ((t, 0) + s • (0, (1 : ℂ)))) =
      fun s => arcTube n (t, 0) + s • d := by
    funext s
    refine PiLp.ext fun k => ?_
    have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
      simp [Complex.exp_ofReal_mul_I_im]
    fin_cases k <;> simp [arcTube, d, halfCircleFrame, hre, him, -Circle.coe_exp] <;> ring
  rw [e]
  exact ((hasDerivAt_id' (0 : ℝ)).smul_const d |>.const_add _).deriv.trans (one_smul ℝ d)

theorem arcTube_injOn (n : ℤ) :
    InjOn (arcTube n) {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2} := by
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  let a : ArcParam := (⟨t, ht⟩, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
  let a' : ArcParam := (⟨t', ht'⟩, ⟨w', mem_closedBall_zero_iff.2 hw'⟩)
  have e : bottomArcPoint (twistDisc n a) = bottomArcPoint (twistDisc n a') := by
    rw [← arcTube_eq n a.1 a.2, ← arcTube_eq n a'.1 a'.2]
    exact h
  have h' : bottomArc (twistDisc n a) = bottomArc (twistDisc n a') := Subtype.ext e
  have hp : a = a' := twistDisc_injective n (bottomArc_injective h')
  exact Prod.ext (congrArg (fun p : ArcParam => (p.1 : ℝ)) hp)
    (congrArg (fun p : ArcParam => (p.2 : ℂ)) hp)

theorem arcTube_interior (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |arcTube n (t, w) 0| < 1 ∧ |arcTube n (t, w) 1| < 1 ∧ |arcTube n (t, w) 2| < 1 := by
  rw [arcTube_eq n ⟨t, Ioo_subset_Icc_self ht⟩ ⟨w, mem_closedBall_zero_iff.2 hw⟩]
  set p := twistDisc n (⟨t, Ioo_subset_Icc_self ht⟩, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
  obtain ⟨⟨a1, a1'⟩, a2, a3, -⟩ := bottomArcPoint_bounds p
  have c := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
  have d := Real.sin_le_one (Real.pi * t)
  have d' : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ht.1) (mul_lt_of_lt_one_right Real.pi_pos ht.2)
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
    simp [bottomArcPoint, p, twistDisc] at a1 a1' a2 a3 ⊢ <;> nlinarith

/-- The tube of framing zero around the ring. -/
def ringTube (p : ℝ × ℂ) : Space :=
  !₂[(1 / 2 + p.2.im / 12) * Real.cos (2 * Real.pi * p.1), -(p.2.re / 12),
    (1 / 2 + p.2.im / 12) * Real.sin (2 * Real.pi * p.1)]

theorem contDiff_ringTube : ContDiff ℝ ∞ ringTube := by
  have him := Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
  have hre := Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
  have hrad := contDiff_const (c := (1 / 2 : ℝ)).add (him.div_const 12)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact hrad.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  · exact (hre.div_const 12).neg
  · exact hrad.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))

theorem ringTube_core (t : ℝ) : ringTube (t, 0) = ringCore t := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [ringTube, ringCore] <;> ring

theorem fderiv_ringTube (t : ℝ) :
    fderiv ℝ ringTube (t, 0) (0, 1) = (1 / 12 : ℝ) • !₂[(0 : ℝ), -1, 0] := by
  set d : Space := (1 / 12 : ℝ) • !₂[(0 : ℝ), -1, 0]
  rw [← (contDiff_ringTube.differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv]
  have e : (fun s : ℝ => ringTube ((t, 0) + s • (0, (1 : ℂ)))) =
      fun s => ringTube (t, 0) + s • d := by
    funext s
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [ringTube, d] <;> ring
  rw [e]
  exact ((hasDerivAt_id' (0 : ℝ)).smul_const d |>.const_add _).deriv.trans (one_smul ℝ d)

/-- The solid torus in the tube of the ring: the position along it and the disc coordinate. -/
def ringGlue (p : Circle × closedBall (0 : ℂ) 1) : Space :=
  !₂[(1 / 2 + (p.2 : ℂ).im / 12) * (p.1 : ℂ).re, -((p.2 : ℂ).re / 12),
    (1 / 2 + (p.2 : ℂ).im / 12) * (p.1 : ℂ).im]

theorem continuous_ringGlue : Continuous ringGlue := by
  unfold ringGlue
  fun_prop

theorem ringGlue_exp (t : ℝ) (w : closedBall (0 : ℂ) 1) :
    ringGlue (Circle.exp (2 * Real.pi * t), w) = ringTube (t, (w : ℂ)) := by
  simp only [ringGlue, ringTube, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem ringTube_periodic (t : ℝ) (w : ℂ) : ringTube (t + 1, w) = ringTube (t, w) := by
  simp only [ringTube, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A point of the tube determines its parameters. -/
theorem ringTube_eq {p q : ℝ × ℂ} (hp : ‖p.2‖ ≤ 2) (hq : ‖q.2‖ ≤ 2)
    (h : ringTube p = ringTube q) :
    Circle.exp (2 * Real.pi * p.1) = Circle.exp (2 * Real.pi * q.1) ∧ p.2 = q.2 := by
  obtain ⟨t, w⟩ := p
  obtain ⟨t', w'⟩ := q
  have e0 := congrArg (fun x : Space => x 0) h
  have e1 := congrArg (fun x : Space => x 1) h
  have e2 := congrArg (fun x : Space => x 2) h
  simp [ringTube] at e0 e1 e2
  have hR : ∀ v : ℂ, ‖v‖ ≤ 2 → 0 < 1 / 2 + v.im / 12 := fun v hv => by
    linarith [(abs_le.1 ((Complex.abs_im_le_norm v).trans hv)).1]
  have r1 := hR w hp
  have r2 := hR w' hq
  simp only [one_div] at r1 r2
  set R := (2 : ℝ)⁻¹ + w.im / 12 with hRdef
  set R' := (2 : ℝ)⁻¹ + w'.im / 12 with hR'def
  have hsq : R ^ 2 = R' ^ 2 := by
    linear_combination (R * Real.cos (2 * Real.pi * t) + R' * Real.cos (2 * Real.pi * t')) * e0 +
      (R * Real.sin (2 * Real.pi * t) + R' * Real.sin (2 * Real.pi * t')) * e2 -
      R ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t) +
      R' ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t')
  have hRR := (pow_left_inj₀ r1.le r2.le two_ne_zero).1 hsq
  rw [hRR] at e0 e2
  refine ⟨Subtype.ext (Complex.ext ?_ ?_), Complex.ext (by linarith)
    (by rw [hRdef, hR'def] at hRR; linarith)⟩
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    exact mul_left_cancel₀ r2.ne' e0
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    exact mul_left_cancel₀ r2.ne' e2

theorem ringTube_injOn : InjOn ringTube {p | p.1 ∈ Ico (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2} := by
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  obtain ⟨e, rfl⟩ := ringTube_eq hw hw' h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
  have hpi := Real.pi_pos
  have hm' : t = t' + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by linarith [ht.1, ht'.2]
    have h2 : (m : ℝ) < 1 := by linarith [ht.2, ht'.1]
    norm_cast at h1 h2
    omega
  subst hm0
  simp at hm'
  exact Prod.ext hm' rfl

theorem ringTube_interior (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |ringTube (t, w) 0| < 1 ∧ |ringTube (t, w) 1| < 1 ∧ |ringTube (t, w) 2| < 1 := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have c := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
  have s := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
    simp [ringTube] <;> nlinarith

theorem ringGlue_injective : Function.Injective ringGlue := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  obtain ⟨s, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
  obtain ⟨s', rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u'
  have k : ∀ x : ℝ, 2 * Real.pi * (x / (2 * Real.pi)) = x := fun x => by field_simp
  rw [← k s, ← k s', ringGlue_exp, ringGlue_exp] at h
  obtain ⟨e, e'⟩ := ringTube_eq ((mem_closedBall_zero_iff.1 w.2).trans one_le_two)
    ((mem_closedBall_zero_iff.1 w'.2).trans one_le_two) h
  rw [k, k] at e
  exact Prod.ext e (Subtype.ext e')

end FiniteTypeFoundations

end
