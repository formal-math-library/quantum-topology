/-
A disc with two positive punctures and a negative one, along the long axis of the ellipse.
-/
import Canon.Lemmas.ContactCurves.EnhancedRegularity.BranchedStrip

/-!
# A disc that the product counts, with a negative puncture

For the ellipse and the fibre over its centre the strip over the chord along the long axis is
composed with the map `log (z + 1) - log (z - 1) / 2 + π i / 2` of the half plane onto the strip
with a slit that runs up its middle.  For every cylindrical structure this is a disc with positive
punctures at infinity and at `1`, at the chords between the centre and the vertices, and a negative
one at `-1`, at the whole axis.

## Main definitions

* `ComplementaryLemmas.RisingStrip.risingStrip`: the disc.
-/

noncomputable section

namespace ComplementaryLemmas.RisingStrip

open KnotContact ContactCurves.EnhancedRegularity
open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Metric

/-- The map of the closed half plane onto the slit strip. -/
def slitMap (z : ℂ) : ℂ :=
  halfLog (z + 1) - halfLog (z - 1) / 2 + Real.pi / 2 * I

/-- The map of the disc: the cylinder over the long axis at the points of the slit strip. -/
def risingMap (z : ℂ) : Phase :=
  chordCylinder longAxis (slitMap z)

theorem risingMap_apply (z : ℂ) : risingMap z =
    (!₂[2, 0, 0] + (4 / Real.pi * (slitMap z).im) • axis,
      Real.exp (4 / Real.pi * (slitMap z).re) • axis) := by
  simp only [risingMap, chordCylinder, longAxis, axis]
  congr 2
  congr 1
  ring

theorem risingMap_snd_ne_zero (z : ℂ) : (risingMap z).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero longAxis)

/-! ### The boundary -/

/-- The height in the strip on the three boundary arcs. -/
theorem slitMap_im_real {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) :
    (slitMap s).im = if 1 < s then Real.pi / 2 else if -1 < s then 0 else Real.pi := by
  have e1 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [slitMap, e1, e2]
  split_ifs with a b
  · rw [halfLog_ofReal_pos (s := s + 1) (by linarith),
      halfLog_ofReal_pos (s := s - 1) (by linarith)]
    simp
  · have ha := lt_of_le_of_ne (not_lt.1 a) h1
    rw [halfLog_ofReal_pos (s := s + 1) (by linarith),
      halfLog_ofReal_neg (s := s - 1) (by linarith)]
    simp
  · have hb := lt_of_le_of_ne (not_lt.1 b) h2
    rw [halfLog_ofReal_neg (s := s + 1) (by linarith),
      halfLog_ofReal_neg (s := s - 1) (by linarith)]
    simp

theorem fst_right {s : ℝ} (h : 1 < s) : (risingMap s).1 = 0 := by
  rw [risingMap_apply, slitMap_im_real h.ne' (by linarith), if_pos h]
  ext i
  fin_cases i <;> simp [axis]
  field_simp
  norm_num

theorem fst_middle {s : ℝ} (h : -1 < s) (h' : s < 1) : (risingMap s).1 = !₂[2, 0, 0] := by
  rw [risingMap_apply, slitMap_im_real h'.ne h.ne', if_neg (not_lt.2 h'.le), if_pos h]
  simp

theorem fst_left {s : ℝ} (h : s < -1) : (risingMap s).1 = !₂[-2, 0, 0] := by
  rw [risingMap_apply, slitMap_im_real (by linarith) h.ne, if_neg (by linarith),
    if_neg (not_lt.2 h.le)]
  ext i
  fin_cases i <;> simp [axis]
  norm_num

/-! ### Holomorphy -/

theorem hasDerivAt_slitMap {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    HasDerivAt slitMap ((z + 1)⁻¹ - (z - 1)⁻¹ / 2) z :=
  (((hasDerivAt_halfLog (sub_one_mem hz).2
    (by rwa [← sub_neg_eq_add, sub_ne_zero])).comp_add_const z 1).sub
    (((hasDerivAt_halfLog (sub_one_mem hz).1 (sub_ne_zero.2 h1)).comp_sub_const z 1).div_const
      2)).add_const _

theorem contDiffAt_risingMap {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    ContDiffAt ℝ ∞ risingMap z :=
  (contDiff_chordCylinder longAxis).contDiffAt.comp z
    ((((contDiffAt_halfLog_of_mem (mem_slitPlane (sub_one_mem hz).2
      (by rwa [← sub_neg_eq_add, sub_ne_zero]))).comp z (contDiffAt_id.add contDiffAt_const)).sub
      (((contDiffAt_halfLog_of_mem (mem_slitPlane (sub_one_mem hz).1 (sub_ne_zero.2 h1))).comp z
        (contDiffAt_id.sub contDiffAt_const)).div_const 2)).add contDiffAt_const)

/-- The map solves the equation of every cylindrical structure. -/
theorem fderivWithin_risingMap {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) {z : ℂ}
    (hz : z ∈ upperHalf) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    fderivWithin ℝ risingMap upperHalf z 1 +
      J (risingMap z) (fderivWithin ℝ risingMap upperHalf z I) = 0 := by
  have hd : HasFDerivAt risingMap _ z := (hasFDerivAt_chordCylinder longAxis _).comp z
    ((hasDerivAt_slitMap hz h1 h2).hasFDerivAt.restrictScalars ℝ)
  rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz)]
  set w := slitMap z
  set a := (z + 1)⁻¹ - (z - 1)⁻¹ / 2
  set ρ := Real.exp (longAxis.length / Real.pi * w.re) with hρ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, one_mul,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, zero_sub, zero_add]
  rw [show risingMap z = (longAxis.start.1 + (w.im / Real.pi * longAxis.length) •
    longAxis.start.2, ρ • longAxis.start.2) from rfl, apply_line hJ longAxis _ (Real.exp_pos _)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_zero]
    match_scalars
    field_simp
    simp only [ρ]
    ring_nf
  · simp only [Prod.snd_add, Prod.snd_zero]
    match_scalars
    ring

/-! ### The ends -/

/-- The difference from the cylinder over a part of the axis that begins at the height `β`. -/
theorem gap_eq {z V r : ℂ} {T β l : ℝ} {x : Phase} (h2 : x.2 = axis)
    (h1 : x.1 = !₂[2, 0, 0] + (4 / Real.pi * β) • axis)
    (e : slitMap z = (T / 4 : ℝ) * V + β * I + l + r) :
    ((risingMap z).1 - (flowCylinder x T V).1, ‖(flowCylinder x T V).2‖⁻¹ •
      ((risingMap z).2 - Real.exp (4 / Real.pi * l) • (flowCylinder x T V).2)) =
      endGap (Real.exp (4 / Real.pi * l)) (2 * r) := by
  simp only [risingMap_apply, e, flowCylinder, h1, h2, endGap, norm_smul, Real.norm_eq_abs,
    Real.abs_exp, norm_axis, mul_one, Complex.add_im, Complex.add_re, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, add_zero]
  have e2 : (2 * r).re = 2 * r.re ∧ (2 * r).im = 2 * r.im := by simp
  rw [e2.1, e2.2]
  refine Prod.ext ?_ ?_
  · match_scalars <;> ring
  · have : 4 / Real.pi * (T / 4 * V.re + l + r.re) =
      T / Real.pi * V.re + 4 / Real.pi * l + 2 / Real.pi * (2 * r.re) := by ring
    rw [this, Real.exp_add, Real.exp_add]
    match_scalars
    field_simp

/-- At infinity the map converges to the cylinder over the far half of the axis. -/
theorem asymptotic_top : IsAsymptoticToCylinder risingMap 0 1 (toFarVertex.cylinder false) := by
  have hG : ContDiffOn ℝ ∞ (fun η : ℂ => endGap (Real.exp (4 / Real.pi * 0))
      (2 * (Complex.log (1 + η) - Complex.log (1 - η) / 2))) (ball 0 1) := by
    intro η hη
    have hn : ‖η‖ < 1 := by simpa using hη
    have hr := abs_lt.1 ((Complex.abs_re_le_norm η).trans_lt hn)
    have hs : ∀ s : ℂ, |s.re| < 1 → ContDiffAt ℝ ∞ Complex.log (1 + s) := fun s hs =>
      (analyticAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (by
        simpa using neg_lt_iff_pos_add'.1 (abs_lt.1 hs).1)))).contDiffAt.restrict_scalars ℝ
    have h1 := hs η (abs_lt.2 hr)
    have h2 := hs (-η) (by simpa using abs_lt.2 hr)
    rw [← sub_eq_add_neg] at h2
    exact ((contDiff_endGap _).contDiffAt.comp η (contDiffAt_const.mul
      ((h1.comp η (contDiffAt_const.add contDiffAt_id)).sub
        ((h2.comp η (contDiffAt_const.sub contDiffAt_id)).div_const 2)))).contDiffWithinAt
  refine ⟨_, Real.exp_pos _, isExpDecaying_of_exp_neg hG (by simp [endGap]) fun w hw hr =>
    gap_eq (T := 2) (β := Real.pi / 2) rfl ?_ ?_⟩
  · ext i
    fin_cases i <;> simp [toFarVertex, axis]
    field_simp
    norm_num
  · have hsmall : ‖Complex.exp (-w)‖ < 1 := by
      simpa [Complex.norm_exp] using lt_trans zero_lt_one hr
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hsmall)
    have e1 := halfLog_exp_sub (b := 1) hw (by simp at hre ⊢; linarith)
    have e2 := halfLog_exp_sub (b := -1) hw (by simp at hre ⊢; linarith)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] at e1 e2
    rw [Complex.ofReal_zero, zero_add, slitMap, e1, e2, cond_false]
    push_cast
    ring

/-- The logarithm near `b` as a function of the difference. -/
theorem contDiffAt_halfLog_sub {b : ℝ} (hb : 1 ≤ |b|) {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (fun η : ℂ => halfLog ((b : ℂ) - η)) η := by
  have hr := (Complex.abs_re_le_norm η).trans_lt (by simpa using hη : ‖η‖ < 1)
  have hne : b - η.re ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at hb
    exact absurd hr (not_lt.2 hb)
  exact (contDiffAt_halfLog_of_mem (Complex.mem_slitPlane_iff.2 (Or.inr (by
    simpa [sub_eq_zero, eq_comm] using hne)))).comp η (contDiffAt_const.sub contDiffAt_id)

/-- At `-1` the map converges to the cylinder over the whole axis. -/
theorem asymptotic_left : IsAsymptoticToCylinder risingMap (-1) (-1) (fullAxis.cylinder false) := by
  have hG : ContDiffOn ℝ ∞ (fun η : ℂ => endGap (Real.exp (4 / Real.pi * (-Real.log 2 / 2)))
      (2 * (-(halfLog (((-2 : ℝ) : ℂ) - η) - halfLog ((-2 : ℝ) : ℂ)) / 2))) (ball 0 1) :=
    fun η hη => ((contDiff_endGap _).contDiffAt.comp η (contDiffAt_const.mul
      (((contDiffAt_halfLog_sub (by norm_num) hη).sub contDiffAt_const).neg.div_const
        2))).contDiffWithinAt
  refine ⟨_, Real.exp_pos _, isExpDecaying_neg_of_exp hG (by simp [endGap]) fun w hw hr =>
    gap_eq (T := 4) (β := 0) rfl (by simp [fullAxis, longAxis]) ?_⟩
  have hw' := endFlip_mem hw
  have he : Complex.exp (endFlip w) = -Complex.exp (-w) := by rw [exp_endFlip, Complex.exp_neg]
  have h0 : halfLog (-Complex.exp (-w)) = endFlip w := by rw [← he, halfLog_exp hw'.1 hw'.2]
  rw [halfLog_ofReal_neg (by norm_num), slitMap, he,
    show ((-1 : ℝ) : ℂ) + -Complex.exp (-w) + 1 = -Complex.exp (-w) by push_cast; ring, h0,
    show ((-1 : ℝ) : ℂ) + -Complex.exp (-w) - 1 = ((-2 : ℝ) : ℂ) - Complex.exp (-w) by
      push_cast; ring, cond_false]
  push_cast
  ring_nf

/-- At `1` the map converges to the cylinder over the near half of the axis, turned about. -/
theorem asymptotic_right :
    IsAsymptoticToCylinder risingMap 1 (-1) (fromNearVertex.cylinder true) := by
  have hG : ContDiffOn ℝ ∞ (fun η : ℂ => endGap (Real.exp (4 / Real.pi * Real.log 2))
      (2 * (halfLog (((2 : ℝ) : ℂ) - η) - halfLog ((2 : ℝ) : ℂ)))) (ball 0 1) :=
    fun η hη => ((contDiff_endGap _).contDiffAt.comp η (contDiffAt_const.mul
      ((contDiffAt_halfLog_sub (by norm_num) hη).sub contDiffAt_const))).contDiffWithinAt
  refine ⟨_, Real.exp_pos _, isExpDecaying_neg_of_exp hG (by simp [endGap]) fun w hw hr =>
    gap_eq (T := 2) (β := 0) rfl (by simp [fromNearVertex, longAxis]) ?_⟩
  have hw' := endFlip_mem hw
  have he : Complex.exp (endFlip w) = -Complex.exp (-w) := by rw [exp_endFlip, Complex.exp_neg]
  have h0 : halfLog (-Complex.exp (-w)) = endFlip w := by rw [← he, halfLog_exp hw'.1 hw'.2]
  rw [halfLog_ofReal_pos (by norm_num), slitMap, he,
    show ((1 : ℝ) : ℂ) + -Complex.exp (-w) - 1 = -Complex.exp (-w) by push_cast; ring, h0,
    show ((1 : ℝ) : ℂ) + -Complex.exp (-w) + 1 = ((2 : ℝ) : ℂ) - Complex.exp (-w) by
      push_cast; ring, cond_true]
  push_cast
  ring

theorem isToKnot_toFarVertex : toFarVertex.IsToKnot :=
  ⟨axis_mem_fibre, toFarVertex.finish_mem.resolve_right fun h => by
    have := congrArg (fun v : Space => v 0) h.1
    simp [toFarVertex, reebFlow, axis] at this⟩

theorem isFromKnot_fromNearVertex : fromNearVertex.IsFromKnot :=
  ⟨longAxis.start_mem, by
    ext i
    fin_cases i <;> simp [LinkChord.finish, fromNearVertex, reebFlow, longAxis],
    norm_chord_covector longAxis⟩

/-- The disc: positive punctures at the two halves of the axis, a negative one at the whole. -/
def risingStrip {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) :
    LinkDisc ellipse 0 J where
  arity := 2
  puncture := ![-1, 1]
  puncture_strictMono := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  isPositive := ![false, true]
  toFun := risingMap
  top := toFarVertex
  chord := ![fullAxis, fromNearVertex]
  shape := by
    refine .inr ⟨isToKnot_toFarVertex, 1, rfl, rfl, isFromKnot_fromNearVertex, fun j hj => ?_⟩
    fin_cases j
    · exact ⟨rfl, longAxis.start_mem, longAxis.finish_mem⟩
    · exact absurd rfl hj
  contDiffOn z hz := (contDiffAt_risingMap hz.1 (by simpa using hz.2 1)
    (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := risingMap_snd_ne_zero z
  holomorphic z hz := fderivWithin_risingMap hJ hz.1 (by simpa using hz.2 1)
    (by simpa using hz.2 0)
  boundary s hs := by
    have h1 : s ≠ 1 := by simpa using hs 1
    have h2 : s ≠ -1 := by simpa using hs 0
    have hne := risingMap_snd_ne_zero s
    have key : ∀ x ∈ unitConormal ellipse, x.2 = axis → (risingMap s).1 = x.1 →
        risingMap s ∈ conormalCone ellipse := by
      rintro x ⟨t, ht, -, ho⟩ hd he
      refine ⟨hne, t, by rw [he, ht], ?_⟩
      rw [risingMap_apply, real_inner_smul_left, ← hd, ho, mul_zero]
    rcases lt_or_gt_of_ne h1 with ha | ha
    · rcases lt_or_gt_of_ne h2 with hb | hb
      · exact Or.inl (key _ longAxis.finish_mem rfl ((fst_left hb).trans longAxis_finish.symm))
      · exact Or.inl (key _ longAxis.start_mem rfl (fst_middle hb ha))
    · exact Or.inr ⟨fst_right ha, hne⟩
  asymptotic_top := asymptotic_top
  cylindrical := hJ
  asymptotic i := by
    fin_cases i
    · exact asymptotic_left
    · exact asymptotic_right

/-- It has the shape that the product counts. -/
theorem isProductShape_risingStrip {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) :
    (risingStrip hJ).IsProductShape :=
  ⟨isToKnot_toFarVertex, two_pos, rfl, isFromKnot_fromNearVertex, fun i hi => by
    obtain rfl : i = (0 : Fin 2) := Fin.ext (Nat.lt_one_iff.1 hi)
    rfl⟩

end ComplementaryLemmas.RisingStrip
