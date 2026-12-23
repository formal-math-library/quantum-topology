/-
A branched disc along the long axis of the ellipse, through the centre.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.FlowStructure
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.KnotContact.StripShift

/-!
# The branched disc along the long axis

For the ellipse and the fibre over its centre the chord along the long axis passes the centre.  The
strip over that chord, composed with the branched map `(log (z - 1) + log (z + 1)) / 2` of the
half plane onto the strip, is for every cylindrical structure a disc with one positive puncture,
at that chord, and negative ones at the two chords between the centre and the vertices.

## Main definitions

* `ContactCurves.EnhancedRegularity.branchedStrip`: the disc.
-/

noncomputable section

namespace ContactCurves.EnhancedRegularity

open KnotContact
open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter Metric

/-- The unit covector along the long axis, from `(2, 0, 0)` to `(-2, 0, 0)`. -/
def axis : Space := !₂[-1, 0, 0]

theorem norm_axis : ‖axis‖ = 1 := norm_vec_eq_one (by ring)

/-- The logarithm of `(z - 1) (z + 1)` on the closed half plane. -/
def logPair (z : ℂ) : ℂ :=
  halfLog (z - 1) + halfLog (z + 1)

/-- The map: the cylinder over the long axis at half that logarithm. -/
def branchedMap (z : ℂ) : Phase :=
  chordCylinder longAxis (logPair z / 2)

theorem branchedMap_apply (z : ℂ) : branchedMap z =
    (!₂[2, 0, 0] + (2 / Real.pi * (logPair z).im) • axis,
      Real.exp (2 / Real.pi * (logPair z).re) • axis) := by
  simp only [branchedMap, chordCylinder, longAxis, axis, Complex.div_ofNat_re, Complex.div_ofNat_im]
  congr 2 <;> (congr 1; ring)

theorem branchedMap_fst_eq (z : ℂ) :
    (branchedMap z).1 = !₂[2 - 2 / Real.pi * (logPair z).im, 0, 0] := by
  rw [branchedMap_apply]
  ext i
  fin_cases i <;> simp [axis]
  ring

theorem branchedMap_snd_ne_zero (z : ℂ) : (branchedMap z).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero longAxis)

theorem sub_one_mem {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (z - 1).im ∧ 0 ≤ (z + 1).im := by
  simp [hz]

theorem halfLog_im_mem {z : ℂ} (h : 0 ≤ z.im) :
    0 ≤ (halfLog z).im ∧ (halfLog z).im ≤ Real.pi := by
  have harg : |Complex.arg (-I * z)| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using h)
  obtain ⟨h1, h2⟩ := abs_le.1 harg
  simp only [halfLog, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  constructor <;> linarith

theorem halfLog_re {z : ℂ} : (halfLog z).re = Real.log ‖z‖ := by
  simp [halfLog, Complex.log_re]

theorem halfLog_ofReal_pos {s : ℝ} (hs : 0 < s) : halfLog (s : ℂ) = Real.log s := by
  have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hs]
  rw [e, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]

theorem halfLog_ofReal_neg {s : ℝ} (hs : s < 0) :
    halfLog (s : ℂ) = Real.log (-s) + Real.pi * I := by
  have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    simp
  rw [e, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]

/-- The imaginary part of the logarithm on the three boundary arcs. -/
theorem logPair_im_real {s : ℝ} (h1 : s ≠ 1) (h2 : s ≠ -1) :
    (logPair s).im = if 1 < s then 0 else if -1 < s then Real.pi else 2 * Real.pi := by
  have e1 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [logPair, e1, e2]
  split_ifs with a b
  · rw [halfLog_ofReal_pos (by linarith), halfLog_ofReal_pos (by linarith)]
    simp
  · rw [halfLog_ofReal_neg (by push Not at a; linarith [lt_of_le_of_ne a h1]),
      halfLog_ofReal_pos (by linarith)]
    simp
  · push Not at b
    rw [halfLog_ofReal_neg (by push Not at a; linarith [lt_of_le_of_ne a h1]),
      halfLog_ofReal_neg (by linarith [lt_of_le_of_ne b h2])]
    simp
    ring

theorem fst_right {s : ℝ} (h : 1 < s) : (branchedMap s).1 = !₂[2, 0, 0] := by
  rw [branchedMap_fst_eq, logPair_im_real h.ne' (by linarith), if_pos h]
  simp

theorem fst_middle {s : ℝ} (h : -1 < s) (h' : s < 1) : (branchedMap s).1 = 0 := by
  rw [branchedMap_fst_eq, logPair_im_real h'.ne h.ne', if_neg (not_lt.2 h'.le), if_pos h]
  ext i
  fin_cases i <;> simp [Real.pi_ne_zero]

theorem fst_left {s : ℝ} (h : s < -1) : (branchedMap s).1 = !₂[-2, 0, 0] := by
  rw [branchedMap_fst_eq, logPair_im_real (by linarith) h.ne, if_neg (by linarith),
    if_neg (not_lt.2 h.le)]
  ext i
  fin_cases i <;> simp
  field_simp
  norm_num

/-- The map stays over the segment between the vertices. -/
theorem norm_branchedMap_fst {z : ℂ} (hz : 0 ≤ z.im) :
    ‖(branchedMap z).1‖ ≤ 2 := by
  obtain ⟨a1, a2⟩ := halfLog_im_mem (sub_one_mem hz).1
  obtain ⟨b1, b2⟩ := halfLog_im_mem (sub_one_mem hz).2
  have hπ := Real.pi_pos
  have hu : 0 ≤ 2 / Real.pi * (logPair z).im := mul_nonneg (by positivity)
    (by simp [logPair]; linarith)
  have hv : 2 / Real.pi * (logPair z).im ≤ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
    simp [logPair]
    linarith
  rw [branchedMap_fst_eq, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨two_pos.le, ?_⟩
  simp [Fin.sum_univ_three]
  nlinarith

theorem hasDerivAt_logPair {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    HasDerivAt logPair ((z - 1)⁻¹ + (z + 1)⁻¹) z :=
  (((hasDerivAt_halfLog (sub_one_mem hz).1 (sub_ne_zero.2 h1)).comp_sub_const z 1)).add
    ((hasDerivAt_halfLog (sub_one_mem hz).2
      (by rwa [← sub_neg_eq_add, sub_ne_zero])).comp_add_const z 1)

theorem contDiffAt_halfLog_of_mem {z : ℂ} (h : -I * z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ halfLog z :=
  (((analyticAt_clog h).contDiffAt.comp z (contDiffAt_const.mul contDiffAt_id)).add
    contDiffAt_const).restrict_scalars ℝ

theorem contDiffAt_logPair {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    ContDiffAt ℝ ∞ logPair z :=
  ((contDiffAt_halfLog_of_mem (mem_slitPlane (sub_one_mem hz).1 (sub_ne_zero.2 h1))).comp z
    (contDiffAt_id.sub contDiffAt_const)).add
    ((contDiffAt_halfLog_of_mem (mem_slitPlane (sub_one_mem hz).2
      (by rwa [← sub_neg_eq_add, sub_ne_zero]))).comp z (contDiffAt_id.add contDiffAt_const))

theorem contDiff_chordCylinder {K : SpaceKnot} (c : ReebChord K) :
    ContDiff ℝ ∞ (chordCylinder c) :=
  contDiff_stripLine c

theorem contDiffAt_branchedMap {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    ContDiffAt ℝ ∞ branchedMap z :=
  (contDiff_chordCylinder longAxis).contDiffAt.comp z
    ((contDiffAt_logPair hz h1 h2).div_const 2)

/-- The derivative of the map. -/
theorem hasFDerivAt_branchedMap {z : ℂ} (hz : 0 ≤ z.im) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    HasFDerivAt branchedMap
      (((((longAxis.length / Real.pi) • Complex.imCLM).smulRight longAxis.start.2).prod
        ((Real.exp (longAxis.length / Real.pi * (logPair z / 2).re) •
          (longAxis.length / Real.pi) • Complex.reCLM).smulRight longAxis.start.2)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (((z - 1)⁻¹ + (z + 1)⁻¹) / 2)).restrictScalars ℝ)) z :=
  (hasFDerivAt_chordCylinder longAxis _).comp z
    (((hasDerivAt_logPair hz h1 h2).div_const 2).hasFDerivAt.restrictScalars ℝ)

/-- The map solves the equation of every cylindrical structure. -/
theorem fderivWithin_branchedMap {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) {z : ℂ}
    (hz : z ∈ upperHalf) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    fderivWithin ℝ branchedMap upperHalf z 1 +
      J (branchedMap z) (fderivWithin ℝ branchedMap upperHalf z I) = 0 := by
  rw [(hasFDerivAt_branchedMap hz h1 h2).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_upperHalf z hz)]
  set w := logPair z / 2
  set a := ((z - 1)⁻¹ + (z + 1)⁻¹) / 2
  set ρ := Real.exp (longAxis.length / Real.pi * w.re) with hρ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, one_mul,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, zero_sub, zero_add]
  rw [show branchedMap z = (longAxis.start.1 + (w.im / Real.pi * longAxis.length) •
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

/-! ### The chords -/

theorem axis_mem_fibre : ((0 : Space), axis) ∈ unitFibre (0 : Space) :=
  ⟨rfl, norm_axis⟩

/-- The chord from the centre to the far vertex. -/
def toFarVertex : LinkChord ellipse 0 where
  start := (0, axis)
  length := 2
  length_pos := two_pos
  start_mem := Or.inr axis_mem_fibre
  finish_mem := Or.inl (by
    obtain ⟨t, ht, hn, ho⟩ := longAxis.finish_mem
    refine ⟨t, ?_, hn, ho⟩
    rw [ht]
    ext i
    fin_cases i <;> simp [reebFlow, longAxis, axis]
    norm_num)

/-- The chord from the near vertex to the centre. -/
def fromNearVertex : LinkChord ellipse 0 where
  start := longAxis.start
  length := 2
  length_pos := two_pos
  start_mem := Or.inl longAxis.start_mem
  finish_mem := Or.inr ⟨by
    ext i
    fin_cases i <;> simp [reebFlow, longAxis],
    norm_chord_covector longAxis⟩

/-- The long axis as a chord of the link. -/
def fullAxis : LinkChord ellipse 0 :=
  ⟨longAxis.start, longAxis.length, longAxis.length_pos, Or.inl longAxis.start_mem,
    Or.inl longAxis.finish_mem⟩

/-! ### The ends -/

/-- The difference from a cylinder as a function of the change `r` of the logarithm: `a` is the
translation in the symplectisation. -/
def endGap (a : ℝ) (r : ℂ) : Phase :=
  ((2 / Real.pi * r.im) • axis, (a * (Real.exp (2 / Real.pi * r.re) - 1)) • axis)

theorem contDiff_endGap (a : ℝ) : ContDiff ℝ ∞ (endGap a) :=
  ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const).prodMk
    ((contDiff_const.mul
      ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).sub
        contDiff_const)).smul contDiff_const)

/-- A map that differs from a cylinder by a smooth function of `exp (-w)` vanishing at the origin
decays at the right end. -/
theorem isExpDecaying_of_exp_neg {g : ℂ → Phase} {G : ℂ → Phase}
    (hG : ContDiffOn ℝ ∞ G (ball 0 1)) (hG0 : G 0 = 0)
    (e : ∀ w ∈ endStrip, 1 < w.re → g w = G (Complex.exp (-w))) : IsExpDecaying 1 g := by
  intro n
  obtain ⟨C, hC⟩ := exists_bound_comp_exp_neg uniqueDiffOn_endStrip isOpen_ball
    (one_half_pos (α := ℝ)) (closedBall_subset_ball one_half_lt_one) hG hG0 n
  refine ⟨1, one_pos, C, max 0 (-Real.log (1 / 2)) + 2, fun w hw hR => ?_⟩
  rw [one_mul] at hR ⊢
  rw [neg_one_mul]
  have h1 : 1 < w.re := by linarith [le_max_left (0 : ℝ) (-Real.log (1 / 2))]
  refine le_of_eq_of_le ?_ (hC w hw (by linarith))
  congr 1
  refine Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ (e w hw h1) n
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1),
    self_mem_nhdsWithin] with v hv hvs
  exact e v hvs hv

/-- Decay at the left end of a map whose flip is such a function. -/
theorem isExpDecaying_neg_of_exp {g : ℂ → Phase} {G : ℂ → Phase}
    (hG : ContDiffOn ℝ ∞ G (ball 0 1)) (hG0 : G 0 = 0)
    (e : ∀ w ∈ endStrip, 1 < w.re → g (endFlip w) = G (Complex.exp (-w))) :
    IsExpDecaying (-1) g := by
  intro n
  obtain ⟨δ, hδ, C, R, hC⟩ :=
    isExpDecaying_of_exp_neg (g := fun w => g (endFlip w)) hG hG0 e n
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  have hre : (endFlip w).re = -1 * w.re := by simp [endFlip]
  have h := hC (endFlip w) (endFlip_mem hw) (by rwa [one_mul, hre])
  rw [one_mul, hre] at h
  refine le_of_eq_of_le ?_ h
  rw [← norm_iteratedFDerivWithin_endFlip (fun u => g (endFlip u)) n hw]
  simp [endFlip_endFlip]

/-- At infinity the map converges to the cylinder over the whole axis. -/
theorem asymptotic_top : IsAsymptoticToCylinder branchedMap 0 1 (fullAxis.cylinder false) := by
  have hG : ContDiffOn ℝ ∞
      (fun η : ℂ => endGap 1 (Complex.log (1 - η) + Complex.log (1 + η))) (ball 0 1) := by
    intro η hη
    have hn : ‖η‖ < 1 := by simpa using hη
    have hr := abs_lt.1 ((Complex.abs_re_le_norm η).trans_lt hn)
    have hs : ∀ s : ℂ, s = -η ∨ s = η →
        ContDiffAt ℝ ∞ Complex.log (1 + s) := fun s hs =>
      ((analyticAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (by
        rcases hs with rfl | rfl <;> simp <;> linarith)))).contDiffAt).restrict_scalars ℝ
    refine ((contDiff_endGap 1).contDiffAt.comp η ?_).contDiffWithinAt
    refine ContDiffAt.add ?_ ((hs η (Or.inr rfl)).comp η (contDiffAt_const.add contDiffAt_id))
    have := (hs (-η) (Or.inl rfl))
    rw [← sub_eq_add_neg] at this
    exact this.comp η (contDiffAt_const.sub contDiffAt_id)
  refine ⟨1, one_pos, isExpDecaying_of_exp_neg hG (by simp [endGap]) fun w hw hr => ?_⟩
  have hsmall : ‖Complex.exp (-w)‖ < 1 := by
    simpa [Complex.norm_exp] using lt_trans zero_lt_one hr
  have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hsmall)
  have e1 := halfLog_exp_sub (b := 1) hw (by simp at hre ⊢; linarith)
  have e2 := halfLog_exp_sub (b := -1) hw (by simp at hre ⊢; linarith)
  have hL : logPair (Complex.exp w) =
      2 * w + (Complex.log (1 - Complex.exp (-w)) + Complex.log (1 + Complex.exp (-w))) := by
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] at e1 e2
    rw [logPair, e1, e2]
    ring
  simp only [Complex.ofReal_zero, zero_add, branchedMap_apply, hL, LinkChord.cylinder, cond_false,
    flowCylinder, fullAxis, longAxis, endGap, one_smul, one_mul, norm_smul, Real.norm_eq_abs,
    Real.abs_exp]
  rw [show (!₂[-1, 0, 0] : Space) = axis from rfl, norm_axis, mul_one]
  refine Prod.ext ?_ ?_
  · simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero]
    match_scalars <;> ring
  · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, mul_add, Real.exp_add]
    match_scalars
    rw [show 2 / Real.pi * (2 * w.re) = 4 / Real.pi * w.re by ring]
    field_simp

/-- At the finite puncture `x`, at distance `2` from the other, the map converges to the cylinder
over the half of the axis there. -/
theorem asymptotic_finite {x : ℝ} (hx : x = 1 ∨ x = -1) (c : LinkChord ellipse 0)
    (hl : c.length = 2) (h2 : c.start.2 = axis)
    (h1 : c.start.1 = !₂[2, 0, 0] + (2 / Real.pi * (halfLog ((2 * x : ℝ) : ℂ)).im) • axis) :
    IsAsymptoticToCylinder branchedMap x (-1) (c.cylinder false) := by
  set b : ℝ := 2 * x with hb
  have hb2 : |b| = 2 := by rcases hx with rfl | rfl <;> norm_num [hb]
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb2
  set a := Real.exp (2 / Real.pi * (halfLog (b : ℂ)).re)
  have hG : ContDiffOn ℝ ∞
      (fun η : ℂ => endGap a (halfLog ((b : ℂ) - η) - halfLog b)) (ball 0 1) := by
    intro η hη
    have hn : ‖η‖ < 1 := by simpa using hη
    have hr := abs_lt.1 ((Complex.abs_re_le_norm η).trans_lt hn)
    have hne : ((b : ℂ) - η).re ≠ 0 := by
      rcases hx with rfl | rfl <;> simp [hb] <;> linarith
    have hs : -I * ((b : ℂ) - η) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inr (by
        simp only [Complex.sub_re, Complex.ofReal_re] at hne
        simp
        contrapose! hne
        linarith))
    exact ((contDiff_endGap a).contDiffAt.comp η
      (((contDiffAt_halfLog_of_mem hs).comp η (contDiffAt_const.sub contDiffAt_id)).sub
        contDiffAt_const)).contDiffWithinAt
  refine ⟨a, Real.exp_pos _, isExpDecaying_neg_of_exp hG (by simp [endGap]) fun w hw hr => ?_⟩
  · have hw' := endFlip_mem hw
    have hL : logPair (x + Complex.exp (endFlip w)) =
        endFlip w + halfLog ((b : ℂ) - Complex.exp (-w)) := by
      have he : Complex.exp (endFlip w) = -Complex.exp (-w) := by
        rw [exp_endFlip, Complex.exp_neg]
      have h0 : halfLog (-Complex.exp (-w)) = endFlip w := by rw [← he, halfLog_exp hw'.1 hw'.2]
      rcases hx with rfl | rfl
      · rw [logPair, he, show ((1 : ℝ) : ℂ) + -Complex.exp (-w) - 1 = -Complex.exp (-w) by simp, h0]
        simp only [hb]
        congr 2
        push_cast
        ring
      · rw [logPair, he,
          show ((-1 : ℝ) : ℂ) + -Complex.exp (-w) + 1 = -Complex.exp (-w) by push_cast; ring, h0,
          add_comm]
        simp only [hb]
        congr 2
        push_cast
        ring
    simp only [branchedMap_apply, hL, LinkChord.cylinder, cond_false, flowCylinder, hl, h1, h2,
      endGap, norm_smul, Real.norm_eq_abs, Real.abs_exp, norm_axis, mul_one, Complex.add_im,
      Complex.add_re, Complex.sub_re, Complex.sub_im]
    refine Prod.ext ?_ ?_
    · match_scalars <;> ring
    · simp only [mul_add, mul_sub, Real.exp_add, Real.exp_sub, a]
      match_scalars
      field_simp

/-- The disc: a positive puncture at the whole axis, negative ones at `-1` and `1` at its two
halves. -/
def branchedStrip {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) :
    LinkDisc ellipse 0 J where
  arity := 2
  puncture := ![-1, 1]
  puncture_strictMono := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  isPositive _ := false
  toFun := branchedMap
  top := fullAxis
  chord := ![toFarVertex, fromNearVertex]
  shape := .inl fun _ => rfl
  contDiffOn z hz := (contDiffAt_branchedMap hz.1 (by simpa using hz.2 1)
    (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := branchedMap_snd_ne_zero z
  holomorphic z hz := fderivWithin_branchedMap hJ hz.1 (by simpa using hz.2 1)
    (by simpa using hz.2 0)
  boundary s hs := by
    have h1 : s ≠ 1 := by simpa using hs 1
    have h2 : s ≠ -1 := by simpa using hs 0
    have hne := branchedMap_snd_ne_zero s
    have key : ∀ x ∈ unitConormal ellipse, x.2 = axis → (branchedMap s).1 = x.1 →
        branchedMap s ∈ conormalCone ellipse := by
      rintro x ⟨t, ht, -, ho⟩ hd he
      refine ⟨hne, t, by rw [he, ht], ?_⟩
      rw [branchedMap_apply, real_inner_smul_left, ← hd, ho, mul_zero]
    rcases lt_or_gt_of_ne h1 with ha | ha
    · rcases lt_or_gt_of_ne h2 with hb | hb
      · exact Or.inl (key _ longAxis.finish_mem rfl ((fst_left hb).trans longAxis_finish.symm))
      · exact Or.inr ⟨fst_middle hb ha, hne⟩
    · exact Or.inl (key _ longAxis.start_mem rfl (fst_right ha))
  asymptotic_top := asymptotic_top
  cylindrical := hJ
  asymptotic i := by
    fin_cases i
    · refine asymptotic_finite (Or.inr rfl) toFarVertex rfl rfl ?_
      rw [halfLog_ofReal_neg (by norm_num)]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one, add_zero]
      ext i
      fin_cases i <;> simp [toFarVertex, axis]
    · refine asymptotic_finite (Or.inl rfl) fromNearVertex rfl rfl ?_
      rw [halfLog_ofReal_pos (by norm_num), Complex.ofReal_im, mul_zero, zero_smul]
      ext i
      fin_cases i <;> simp [fromNearVertex, longAxis]

/-- It has one positive puncture. -/
theorem isDifferentialShape_branchedStrip {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) :
    (branchedStrip hJ).IsDifferentialShape :=
  fun _ => rfl

end ContactCurves.EnhancedRegularity

end
