/-
A disc with one positive puncture that is not regular, for the ellipse and its centre.
-/
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.ContactCurves.EnhancedRegularity.Cokernel
import Canon.Lemmas.ContactCurves.EnhancedRegularity.CutStructure
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.LongAxisRegular
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.OvalChords

/-!
# The branched disc is not regular

For the ellipse, the point at its centre and `cutStructure` the point is off the knot and each
chord is nondegenerate, yet the branched disc along the long axis, of dimension `-1`, is not
regular: the coordinate out of the plane has a cokernel.  The axis meets the link in three points.

## Main statements

* `ContactCurves.EnhancedRegularity.hasMorseLinkChords_centre`: each chord of the ellipse and its
  centre is nondegenerate.
* `ContactCurves.EnhancedRegularity.not_isRegular_branchedStrip`: the disc is not regular.
* `ContactCurves.EnhancedRegularity.exists_not_isRegular_of_differentialShape`: so some disc
  with one positive puncture is not.
-/

noncomputable section

namespace ContactCurves.EnhancedRegularity

open KnotContact Set Filter
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Complex (I)
open LongAxisCapping (frame frame_apply frame_eq_start frame_eq_finish lineDir_pos lineDir_neg
  coneCondition_scale line index)

/-! ### The centre -/

theorem ellipse_ne_centre (s : ℝ) : ellipse 0 s ≠ (0 : Space) := fun h => by
  have a := congrArg (fun v : Space => v 0) h
  have b := congrArg (fun v : Space => v 1) h
  simp [ellipse_apply] at a b
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- Each chord of the ellipse and its centre is nondegenerate. -/
theorem hasMorseLinkChords_centre : HasMorseLinkChords ellipse 0 where
  notMem := ellipse_ne_centre
  pure := det_hessian_ellipse_ne_zero
  mixed s hs := by
    have hpar : ellipse 0 (parameter ellipse (ellipse 0 s)) = ellipse 0 s :=
      Function.invFun_eq (f := fun t => ellipse 0 t) ⟨s, rfl⟩
    have hcos := congrArg (fun v : Space => v 0) hpar
    have hsin := congrArg (fun v : Space => v 1) hpar
    simp [ellipse_apply] at hcos hsin
    have e : footHessian ellipse 0 (ellipse 0 s) = 3 * (Real.sin s ^ 2 - Real.cos s ^ 2) := by
      rw [footHessian, deriv_deriv_ellipse, deriv_ellipse, sub_zero, inner_vec]
      simp only [ellipse_apply] at hcos hsin ⊢
      rw [inner_vec, hcos, hsin]
      ring
    rw [sub_zero, deriv_ellipse, ellipse_apply, inner_vec] at hs
    have h1 := Real.sin_sq_add_cos_sq s
    rcases mul_eq_zero.1 (show Real.sin s * Real.cos s = 0 by linarith) with z | z <;>
      rw [e, z] <;> rw [z] at h1 <;> nlinarith

/-! ### The linearisation along the disc -/

/-- The term of order zero along the disc vanishes. -/
theorem linearPotential_branchedMap {z : ℂ} (hz : z ∈ upperHalf) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    linearPotential cutStructure branchedMap upperHalf z = 0 := by
  rw [linearPotential_cutStructure (u := branchedMap) (S := upperHalf)
    (fun w hw => (norm_branchedMap_fst hw).trans_lt (by norm_num)) hz]
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hud := uniqueDiffOn_upperHalf z hz
  set w := logPair z / 2
  have hl := (((hasDerivAt_logPair hz h1 h2).div_const 2).hasFDerivAt.restrictScalars ℝ)
  have hframe := ((hasFDerivAt_frame_chordCylinder longAxis w).comp z hl).hasFDerivWithinAt
    (s := upperHalf)
  simp only [Function.comp_def] at hframe
  rw [linearPotential, show (fun v => complexFrame flowStructure (branchedMap v)) =
      fun v => complexFrame flowStructure (chordCylinder longAxis (logPair v / 2)) from rfl,
    hframe.fderivWithin hud,
    (hasFDerivAt_branchedMap hz h1 h2).hasFDerivWithinAt.fderivWithin hud]
  set a := ((z - 1)⁻¹ + (z + 1)⁻¹) / 2
  obtain ⟨e1, e2⟩ := frame_equations longAxis w ζ
  set k := longAxis.length / Real.pi
  set ρ := Real.exp (k * w.re)
  set X := complexFrame flowStructure (chordCylinder longAxis w) ζ
  set DJ := fderiv ℝ flowStructure (chordCylinder longAxis w) X with hDJ
  set J := flowStructure (chordCylinder longAxis w)
  set A := -(k • heightPart longAxis.start.2 ζ) with hA
  set B := -((ρ * k) • lengthPart ζ) with hB
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, sub_apply, neg_apply,
    smul_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, one_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_sub, zero_add, zero_apply]
  have key : -((k * a.im) • heightPart longAxis.start.2 ζ) - (ρ * (k * a.re)) • lengthPart ζ +
      J (-((k * a.re) • heightPart longAxis.start.2 ζ) - (ρ * (k * -a.im)) • lengthPart ζ) +
      DJ ((k * a.re) • longAxis.start.2, (ρ * (k * -a.im)) • longAxis.start.2) = 0 := by
    rw [show -((k * a.im) • heightPart longAxis.start.2 ζ) - (ρ * (k * a.re)) • lengthPart ζ =
        a.im • A + a.re • B by rw [hA, hB]; module,
      show -((k * a.re) • heightPart longAxis.start.2 ζ) - (ρ * (k * -a.im)) • lengthPart ζ =
        a.re • A + -a.im • B by rw [hA, hB]; module,
      show ((k * a.re) • longAxis.start.2, (ρ * (k * -a.im)) • longAxis.start.2) =
        a.re • ((k • longAxis.start.2, 0) : Phase) +
          -a.im • ((0 : Space), (ρ * k) • longAxis.start.2) by
        simp only [Prod.smul_mk, smul_zero, smul_smul, Prod.mk_add_mk, add_zero, zero_add]
        ring_nf,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    calc _ = a.re • (B + J A + DJ (k • longAxis.start.2, 0)) +
        a.im • (A - J B - DJ (0, (ρ * k) • longAxis.start.2)) := by module
      _ = 0 := by rw [e1, e2, smul_zero, smul_zero, add_zero]
  rw [show branchedMap z = chordCylinder longAxis w from rfl, key]
  exact inverse_complexFrame_flowStructure (branchedMap_snd_ne_zero z) (map_zero _)

/-- A velocity along the axis has no coordinate out of the plane. -/
theorem inverse_axis_apply_two {z : ℂ} (hz : 0 ≤ z.im) (α β : ℝ) :
    (complexFrame cutStructure (branchedMap z)).inverse (α • axis, β • axis) 2 = 0 := by
  rw [complexFrame_cutStructure (le_trans (norm_branchedMap_fst hz) (by norm_num))]
  obtain ⟨ζ, hζ⟩ :=
    (bijective_complexFrame_flowStructure (branchedMap_snd_ne_zero z)).2 (α • axis, β • axis)
  rw [inverse_complexFrame_flowStructure (branchedMap_snd_ne_zero z) hζ]
  rw [complexFrame_flowStructure, flowStructure_horizontal] at hζ
  have h1 := congrArg (fun v : Phase => v.1 2) hζ
  have h2 := congrArg (fun v : Phase => v.2 2) hζ
  have hn : ‖(branchedMap z).2‖ ≠ 0 := norm_ne_zero_iff.2 (branchedMap_snd_ne_zero z)
  have ha : axis 2 = 0 := by simp [axis]
  have hb : (branchedMap z).2 2 = 0 := by rw [branchedMap_apply]; simp [ha]
  simp [horizontalIm, ha, hn] at h2
  simp [horizontalRe, horizontalIm, ha, hb, h2] at h1
  exact Complex.ext h1 h2

/-- The added variations have no coordinate out of the plane. -/
theorem endVariation_apply_two (j : Fin ((branchedStrip isCylindrical_cutStructure).arity * 2))
    (v : ℂ) : (branchedStrip isCylindrical_cutStructure).endVariation j v 2 = 0 := by
  set D := branchedStrip isCylindrical_cutStructure
  rw [LinkDisc.endVariation, Pi.smul_apply]
  by_cases hv : v ∈ puncturedHalf D.puncture
  · have h1 : v ≠ 1 := by simpa [D, branchedStrip] using hv.2 (1 : Fin 2)
    have h2 : v ≠ -1 := by simpa [D, branchedStrip] using hv.2 (0 : Fin 2)
    split_ifs
    · rw [LinkDisc.radialField, LinkDisc.field, frameField, if_pos hv]
      have := inverse_axis_apply_two hv.1 0 (Real.exp (2 / Real.pi * (logPair v).re))
      rw [zero_smul] at this
      rw [show (D.toFun v).2 = Real.exp (2 / Real.pi * (logPair v).re) • axis by
        simp [D, branchedStrip, branchedMap_apply], show D.toFun v = branchedMap v from rfl, this,
        smul_zero]
    · rw [LinkDisc.translationField, LinkDisc.field, frameField, if_pos hv,
        show D.toFun = branchedMap from rfl,
        (hasFDerivAt_branchedMap hv.1 h1 h2).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_upperHalf v hv.1)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [show longAxis.start.2 = axis from rfl, inverse_axis_apply_two hv.1, smul_zero]
  · split_ifs
    · rw [LinkDisc.radialField, LinkDisc.field, frameField, if_neg hv]
      simp
    · rw [LinkDisc.translationField, LinkDisc.field, frameField, if_neg hv]
      simp

/-- A coordinate that vanishes identically has no derivative. -/
theorem fderivWithin_apply_two {ξ : ℂ → Vec} (h : ∀ v, ξ v 2 = 0) {s : Set ℂ} {z : ℂ}
    (hs : UniqueDiffWithinAt ℝ s z) (u : ℂ) : fderivWithin ℝ ξ s z u 2 = 0 := by
  by_cases hd : DifferentiableWithinAt ℝ ξ s z
  · have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt
      (x := ξ z)).comp_hasFDerivWithinAt z hd.hasFDerivWithinAt
    have e : (fun v => ξ v 2) = fun _ => (0 : ℂ) := funext h
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, e] at this
    have := (this.fderivWithin hs).symm.trans (fderivWithin_const_apply 0)
    exact congrArg (fun L => L u) this
  · simp [fderivWithin_zero_of_not_differentiableWithinAt hd]

theorem coneFrame_eq_linkFrame {x : Phase} (hx : x.1 ≠ 0) :
    linkFrame ellipse (0 : Space) x = coneFrame ellipse x := by
  rw [linkFrame, if_neg hx]

/-- On the three arcs the coordinate out of the plane lies on these lines. -/
theorem boundary_line {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) (v : Fin 3 → ℝ) :
    ∃ t : ℝ, linkCondition ellipse 0 cutStructure (branchedMap s) v 2 =
      t * if 1 < s then 2 - I else if -1 < s then I else 2 + I := by
  have hn := norm_branchedMap_fst (z := (s : ℂ)) (by simp)
  rw [linkCondition, complexFrame_cutStructure (hn.trans (by norm_num))]
  set ρ := Real.exp (2 / Real.pi * (logPair s).re)
  have hρ : 0 < ρ := Real.exp_pos _
  have hsnd : (branchedMap s).2 = ρ • axis := by rw [branchedMap_apply]
  have cone : ∀ x ∈ conormalCone ellipse, x.2 = axis → (branchedMap s).1 = x.1 → x.1 ≠ 0 →
      ((complexFrame flowStructure (branchedMap s)).inverse.comp
        (linkFrame ellipse 0 (branchedMap s))) v 2 = coneCondition ellipse flowStructure x v 2 := by
    intro x hK hd he hne
    rw [coneFrame_eq_linkFrame (by rwa [he]), show branchedMap s = (x.1, ρ • x.2) from
      Prod.ext he (by rw [hsnd, hd])]
    have := coneCondition_scale hK hρ
    rw [coneCondition] at this
    rw [this]
  split_ifs with a b
  · refine ⟨v 1, ?_⟩
    have hx : longAxis.start.1 ≠ 0 := fun e => by
      simpa [longAxis] using congrArg (fun u : Space => u 0) e
    rw [cone _ (FurtherNotions.ConormalCone.start_mem longAxis) rfl (fst_right a) hx,
      ← frame_eq_start le_rfl, frame_apply, lineDir_pos 2 le_rfl]
    simp [index, line]
  · refine ⟨v 2, ?_⟩
    have h0 := fst_middle b (lt_of_le_of_ne (not_lt.1 a) h1)
    rw [ContinuousLinearMap.comp_apply, inverse_complexFrame_flowStructure
      (branchedMap_snd_ne_zero _) (ζ := fun i => (v i : ℂ) * I) ?_]
    rw [linkFrame, if_pos h0, complexFrame_flowStructure, flowStructure_horizontal, h0]
    refine Prod.ext ?_ ?_ <;> ext i <;> simp [horizontalRe, horizontalIm]
  · refine ⟨v 1, ?_⟩
    have hx : longAxis.finish.1 ≠ 0 := fun e => by
      simpa [longAxis_finish] using congrArg (fun u : Space => u 0) e
    rw [cone _ (FurtherNotions.ConormalCone.finish_mem longAxis) rfl
        ((fst_left (lt_of_le_of_ne (not_lt.1 b) h2)).trans longAxis_finish.symm) hx,
      ← frame_eq_finish le_rfl, frame_apply]
    simp [index, (lineDir_neg le_rfl).2.2]

theorem radial_apply_two : fullAxis.radial cutStructure 2 = 0 := by
  have hx : ‖fullAxis.start.1‖ ≤ 3 := by
    rw [show fullAxis.start.1 = !₂[2, 0, 0] from rfl, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    exact ⟨by norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  rw [LinkChord.radial, complexFrame_cutStructure hx]
  have := LongAxisCapping.radialVector_longAxis
  rw [radialVector] at this
  rw [show fullAxis.start = longAxis.start from rfl, this]
  rfl

/-! ### The disc is not regular -/

/-- The right-hand side that is not attained. -/
def obstruction (z : ℂ) : Vec :=
  Pi.single 2 (target z)

theorem target_eq_zero_far {z : ℂ} (h : 3 / 4 ≤ ‖z - I‖) : target z = 0 := by
  simp [target, bump_eq_zero h]

theorem contDiff_target : ContDiff ℝ ∞ target := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases h : ‖z - I‖ < 1
  · have hi : 0 < z.im := by
      have := (Complex.abs_im_le_norm _).trans_lt h
      simp only [Complex.sub_im, Complex.I_im] at this
      linarith [(abs_lt.1 this).1]
    have h1 : z ≠ 1 := fun e => by simp [e] at hi
    have h2 : z ≠ -1 := fun e => by simp [e] at hi
    have hd : ContDiffAt ℝ ∞ dualSolution z :=
      contDiffAt_const.mul (((contDiffAt_const.mul (contDiffAt_logPair hi.le h1 h2))).cexp)
    exact contDiff_bump.contDiffAt.smul (Complex.conjCLE.contDiff.contDiffAt.comp z hd)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards
      [(isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).mem_nhds
      (show (3 / 4 : ℝ) < ‖z - I‖ by linarith [not_lt.1 h])] with y hy
    exact target_eq_zero_far (le_of_lt hy)

theorem isExpDecaying_of_eq_zero {σ : ℝ} {g : ℂ → Vec} (R : ℝ)
    (h : ∀ w ∈ endStrip, R < σ * w.re → g w = 0) : IsExpDecaying σ g := fun n => by
  refine ⟨1, one_pos, 0, R + 1, fun w hw hr => ?_⟩
  have hev : g =ᶠ[𝓝[endStrip] w] fun _ => 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_const.mul Complex.continuous_re)).mem_nhds (show R < σ * w.re by linarith)),
      self_mem_nhdsWithin] with v hv hvs using h v hvs hv
  rw [hev.iteratedFDerivWithin_eq (h w hw (by linarith)) n]
  simp

theorem obstruction_mem_discTargets :
    obstruction ∈ discTargets (branchedStrip isCylindrical_cutStructure).puncture := by
  have far : ∀ z : ℂ, 3 / 4 ≤ ‖z - I‖ → obstruction z = 0 := fun z h => by
    simp [obstruction, target_eq_zero_far h]
  refine ⟨fun z hz => far z ?_, ?_, fun i => ?_, ?_⟩
  · by_contra h
    push Not at h
    have := (Complex.abs_im_le_norm _).trans_lt h
    simp only [Complex.sub_im, Complex.I_im] at this
    have hi : 0 < z.im := by linarith [(abs_lt.1 this).1]
    exact hz ⟨hi.le, fun i e => by rw [e] at hi; simp at hi⟩
  · refine ContDiff.contDiffOn ?_
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) 2).contDiff.comp contDiff_target
  · refine isExpDecaying_of_eq_zero 2 fun w _ hr => ?_
    rw [far, smul_zero]
    have hsmall : ‖Complex.exp w‖ ≤ 1 / 4 := by
      rw [Complex.norm_exp]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp 1
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      calc Real.exp w.re ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 1 / 4 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h4
    set x := (branchedStrip isCylindrical_cutStructure).puncture i
    have h1 : (1 : ℝ) ≤ ‖(x : ℂ) - I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) - I)
      simpa using this
    have := norm_sub_le_norm_add ((x : ℂ) - I) (Complex.exp w)
    rw [show (x : ℂ) + Complex.exp w - I = (x : ℂ) - I + Complex.exp w by ring]
    linarith
  · refine isExpDecaying_of_eq_zero 2 fun w _ hr => ?_
    rw [far, smul_zero]
    have h1 : (2 : ℝ) ≤ ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]
    have := norm_sub_norm_le (Complex.exp w) I
    simp at this
    linarith

/-- A section of the disc is bounded out of the plane. -/
theorem exists_bound_sections {ξ : ℂ → Vec}
    (hξ : ξ ∈ (branchedStrip isCylindrical_cutStructure).sections) :
    ∃ M, ∀ z : ℂ, 0 ≤ z.im → z ≠ 1 → z ≠ -1 → ‖ξ z 2‖ ≤ M := by
  obtain ⟨-, hs, -, hfin, a, htop⟩ := hξ
  set D := branchedStrip isCylindrical_cutStructure
  have hend : ∀ i : Fin 2, ∃ r > 0, ∃ C, ∀ z : ℂ, 0 ≤ z.im → z ≠ (D.puncture i : ℂ) →
      ‖z - D.puncture i‖ < r → ‖ξ z 2‖ ≤ C := by
    intro i
    obtain ⟨δ, hδ, C, R, hC⟩ := hfin i 0
    refine ⟨Real.exp (-(max R 0)), Real.exp_pos _, max C 0, fun z hz hne hr => ?_⟩
    set η := z - (D.puncture i : ℂ) with hη
    have h0 : η ≠ 0 := sub_ne_zero.2 hne
    set w := Complex.log η
    have hw : w ∈ endStrip := by
      refine ⟨?_, (Complex.log_im η).trans_le (Complex.arg_le_pi η)⟩
      simp only [w, Complex.log_im]
      exact Complex.arg_nonneg_iff.2 (by simp [η, hz])
    have hre : w.re < -(max R 0) := by
      simp only [w, Complex.log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 hr
    have := hC w hw (by linarith [le_max_left R 0])
    rw [norm_iteratedFDerivWithin_zero, Complex.exp_log h0, hη, add_sub_cancel] at this
    refine (norm_le_pi_norm (ξ z) 2).trans (this.trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (le_max_right C 0) (Real.exp_le_one_iff.2 (by
        nlinarith [le_max_right R 0])))
  obtain ⟨δ, hδ, C₂, R, hC⟩ := htop 0
  set B := Real.exp (max R 0)
  have hfar : ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖ξ z 2‖ ≤ max C₂ 0 := fun z hz hB => by
    have h0 : z ≠ 0 := fun e => by
      rw [e, norm_zero] at hB
      exact absurd hB (not_le.2 (Real.exp_pos _))
    set w := Complex.log z
    have hw : w ∈ endStrip := ⟨(Complex.log_im z).ge.trans' (Complex.arg_nonneg_iff.2 hz),
      (Complex.log_im z).trans_le (Complex.arg_le_pi z)⟩
    have hre : max R 0 ≤ w.re := by
      simp only [w, Complex.log_re]
      exact (Real.le_log_iff_exp_le (norm_pos_iff.2 h0)).2 hB
    have := hC w hw (by linarith [le_max_left R 0])
    rw [norm_iteratedFDerivWithin_zero, Complex.exp_log h0] at this
    have h2 := (norm_le_pi_norm (ξ z - a • D.top.radial cutStructure) 2).trans this
    rw [Pi.sub_apply, Pi.smul_apply, show D.top.radial cutStructure 2 = 0 from radial_apply_two,
      smul_zero, sub_zero] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (le_max_right C₂ 0) (Real.exp_le_one_iff.2 (by
        nlinarith [le_max_right R 0]))))
  obtain ⟨r₀, hr₀, C₀, hC₀⟩ := hend 0
  obtain ⟨r₁, hr₁, C₁, hC₁⟩ := hend 1
  set S := {z : ℂ | 0 ≤ z.im} ∩ Metric.closedBall 0 B ∩
    {z | r₀ ≤ ‖z - (-1)‖} ∩ {z | r₁ ≤ ‖z - 1‖}
  have hS : IsCompact S :=
    (((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
      ).inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
      ).inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hsub : S ⊆ puncturedHalf D.puncture := fun z ⟨⟨⟨hi, _⟩, ha⟩, hb⟩ => ⟨hi, fun i e => by
    fin_cases i <;> simp [D, branchedStrip] at e
    · simp [e] at ha
      linarith
    · simp [e] at hb
      linarith⟩
  obtain ⟨C, hCb⟩ := hS.exists_bound_of_continuousOn
    ((continuous_apply 2).comp_continuousOn (hs.continuousOn.mono hsub))
  refine ⟨max (max C₀ C₁) (max (max C₂ 0) C), fun z hz h1 h2 => ?_⟩
  by_cases hB : B ≤ ‖z‖
  · exact (hfar z hz hB).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases ha : ‖z - (-1)‖ < r₀
  · exact (hC₀ z hz (by simpa [D, branchedStrip] using h2)
      (by simpa [D, branchedStrip] using ha)).trans ((le_max_left _ _).trans (le_max_left _ _))
  by_cases hb : ‖z - 1‖ < r₁
  · exact (hC₁ z hz (by simpa [D, branchedStrip] using h1)
      (by simpa [D, branchedStrip] using hb)).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact (hCb z ⟨⟨⟨hz, by simpa using le_of_not_ge hB⟩, not_lt.1 ha⟩, not_lt.1 hb⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- The branched disc along the long axis is not regular. -/
theorem not_isRegular_branchedStrip :
    ¬ (branchedStrip isCylindrical_cutStructure).IsRegular := fun h => by
  set D := branchedStrip isCylindrical_cutStructure
  obtain ⟨ξ, hξ, v, hsol⟩ := h obstruction obstruction_mem_discTargets
  obtain ⟨M, hM⟩ := exists_bound_sections hξ
  obtain ⟨-, hs, hbd, -, -⟩ := hξ
  have hmem : ∀ z : ℂ, 0 ≤ z.im → z ≠ 1 → z ≠ -1 → z ∈ puncturedHalf D.puncture :=
    fun z hz h1 h2 => ⟨hz, fun i => by fin_cases i <;> simpa [D, branchedStrip]⟩
  have hne : ∀ {z : ℂ}, 0 < z.im → z ≠ 1 ∧ z ≠ -1 := fun {z} h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have hopen : ∀ {z : ℂ}, 0 < z.im → puncturedHalf D.puncture ∈ 𝓝 z := fun {z} hz =>
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun y (hy : 0 < y.im) => hmem y hy.le (hne hy).1 (hne hy).2
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 2
  refine not_exists_bounded_solution (fun z => ξ z 2) (fun z => pr.comp (fderiv ℝ ξ z))
    (fun s h1 h2 => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun s h1 h2 => ?_) hM
  · have hc := ((continuous_apply 2).comp_continuousOn hs.continuousOn) (s : ℂ)
      (hmem _ (by simp) (by exact_mod_cast h1) (by exact_mod_cast h2))
    refine hc.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show (s : ℂ) ≠ 1 by exact_mod_cast h1)),
      mem_nhdsWithin_of_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show (s : ℂ) ≠ -1 by exact_mod_cast h2))] with y a b c
    exact hmem y a b c
  · exact (pr.hasFDerivAt (x := ξ z)).comp z
      ((hs.contDiffAt (hopen hz)).differentiableAt (by simp)).hasFDerivAt
  · obtain ⟨h1, h2⟩ := hne hz
    have hp := hmem z hz.le h1 h2
    have hB : D.potential z = 0 := linearPotential_branchedMap hz.le h1 h2
    have hend : ∀ j, D.endImage j z 2 = 0 := fun j => by
      rw [LinkDisc.endImage, dbarOperator, if_pos hp, hB, zero_apply, add_zero, Pi.add_apply,
        Pi.smul_apply, fderivWithin_apply_two (endVariation_apply_two j)
          (uniqueDiffOn_upperHalf z hz.le), fderivWithin_apply_two (endVariation_apply_two j)
          (uniqueDiffOn_upperHalf z hz.le), smul_zero, add_zero]
    have e := congrFun (congrFun hsol z) 2
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun j _ => by rw [Pi.smul_apply, Pi.smul_apply, hend, smul_zero]),
      add_zero, dbarOperator, if_pos hp, hB, zero_apply, add_zero,
      fderivWithin_of_mem_nhds (upperHalf_mem_nhds hz)] at e
    simpa [pr, obstruction] using e
  · obtain ⟨t, ht⟩ := hbd s fun i => by fin_cases i <;> simpa [D, branchedStrip]
    rw [← ht]
    exact boundary_line h1 h2 t

/-- For the ellipse, its centre and the cut structure some disc with one positive puncture is not
regular. -/
theorem exists_not_isRegular_of_differentialShape :
    ∃ D : LinkDisc ellipse 0 cutStructure, D.IsDifferentialShape ∧ ¬ D.IsRegular :=
  ⟨_, isDifferentialShape_branchedStrip _, not_isRegular_branchedStrip⟩

end ContactCurves.EnhancedRegularity

end
