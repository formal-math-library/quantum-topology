/-
Ribbons whose framings can be turned towards the depth.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Turning framings towards the depth

Let `T` be the velocity of a ribbon and `e = (1, 0, 0)` the direction of depth. If `T` is not a
multiple of `e`, then `e` and `T × e` span a plane across the ribbon, and the place of a framing
`ν` in this plane, up to a positive factor, is the complex number `depthCoord T ν`. If this number
never lies on a given ray with negative real part, its argument is a smooth function along the
ribbon, and multiplying it by numbers from `1` down to `0` turns the framing into `e` through
framings. So the value of a diagram is that of the diagram with all framings `e`. The same holds
if the number goes once over to the back and returns on the side where it came: on an interval
with ends on the same side of the real axis it avoids the positive half of that axis, and the
negative half elsewhere.

## Main definitions

* `DefectTQFT.FRS.sideways`: the vector `T × e`.
* `DefectTQFT.FRS.depthCoord`: the place of a framing across a ribbon.

## Main results

* `DefectTQFT.FRS.exists_negativeRay`: an omitted ray from two sign rules.
* `DefectTQFT.FRS.exists_depthAngle`: the smooth angle of a framing.
* `DefectTQFT.FRS.exists_depthAngle_passage`: the angle with one passage through the back.
* `DefectTQFT.FRS.presentedVal_eq_of_depthAngle`, `presentedVal_eq_of_depthFramed`,
  `presentedVal_eq_of_depthPassage`: the two values are equal.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology ComplexConjugate

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The vector product of `T` and the direction of depth `(1, 0, 0)`. -/
def sideways (T : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, T.2.2, -T.2.1)

/-- The coordinates of `ν` modulo `T` in the basis `(1, 0, 0)`, `sideways T`, both multiplied by
`T.2.1 ^ 2 + T.2.2 ^ 2`, as a complex number. -/
def depthCoord (T ν : ℝ × ℝ × ℝ) : ℂ :=
  ((ν.1 * (T.2.1 ^ 2 + T.2.2 ^ 2) - T.1 * (T.2.1 * ν.2.1 + T.2.2 * ν.2.2) : ℝ) : ℂ) +
    ((ν.2.1 * T.2.2 - ν.2.2 * T.2.1 : ℝ) : ℂ) * Complex.I

theorem re_depthCoord (T ν : ℝ × ℝ × ℝ) : (depthCoord T ν).re =
    ν.1 * (T.2.1 ^ 2 + T.2.2 ^ 2) - T.1 * (T.2.1 * ν.2.1 + T.2.2 * ν.2.2) := by
  simp only [depthCoord, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re,
    mul_zero, add_zero]

theorem im_depthCoord (T ν : ℝ × ℝ × ℝ) :
    (depthCoord T ν).im = ν.2.1 * T.2.2 - ν.2.2 * T.2.1 := by
  simp only [depthCoord, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im,
    mul_one, zero_add]

/-- The coordinates are coordinates. -/
theorem smul_eq_depthCoord (T ν : ℝ × ℝ × ℝ) : (T.2.1 ^ 2 + T.2.2 ^ 2) • ν =
    (depthCoord T ν).re • ((1, 0, 0) : ℝ × ℝ × ℝ) + (depthCoord T ν).im • sideways T +
      (T.2.1 * ν.2.1 + T.2.2 * ν.2.2) • T := by
  simp only [re_depthCoord, im_depthCoord, sideways, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The coordinates are smooth where the two vectors are. -/
theorem contDiff_depthCoord {T ν : ℝ → ℝ × ℝ × ℝ} (hT : ContDiff ℝ ∞ T) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun s => depthCoord (T s) (ν s) := by
  have h3 : ContDiff ℝ ∞ fun s => (ν s).1 * ((T s).2.1 ^ 2 + (T s).2.2 ^ 2) -
      (T s).1 * ((T s).2.1 * (ν s).2.1 + (T s).2.2 * (ν s).2.2) := by fun_prop
  have h4 : ContDiff ℝ ∞ fun s => (ν s).2.1 * (T s).2.2 - (ν s).2.2 * (T s).2.1 := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h3).add
    ((Complex.ofRealCLM.contDiff.comp h4).mul contDiff_const)

/-- A vector independent of the direction of depth has a horizontal or a vertical part. -/
theorem sq_add_sq_pos_of_independent {T : ℝ × ℝ × ℝ}
    (h : LinearIndependent ℝ ![T, ((1, 0, 0) : ℝ × ℝ × ℝ)]) : 0 < T.2.1 ^ 2 + T.2.2 ^ 2 := by
  by_contra hc
  have h0 : T.2.1 ^ 2 + T.2.2 ^ 2 = 0 := le_antisymm (not_lt.1 hc) (by positivity)
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
  have h3 := LinearIndependent.pair_iff.1 h 1 (-T.1) (by
    simp [Prod.ext_iff, sq_eq_zero_iff.1 h1, sq_eq_zero_iff.1 h2])
  exact one_ne_zero h3.1

/-- The place across a ribbon of a framing is not the origin. -/
theorem depthCoord_ne_zero {T ν : ℝ × ℝ × ℝ} (hT : 0 < T.2.1 ^ 2 + T.2.2 ^ 2)
    (h : LinearIndependent ℝ ![T, ν]) : depthCoord T ν ≠ 0 := fun h0 => by
  have he := smul_eq_depthCoord T ν
  rw [h0, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, zero_add, zero_add] at he
  exact hT.ne' (LinearIndependent.pair_iff.1 h _ _ (by rw [he, ← add_smul, neg_add_cancel,
    zero_smul] : -(T.2.1 * ν.2.1 + T.2.2 * ν.2.2) • T + (T.2.1 ^ 2 + T.2.2 ^ 2) • ν = 0)).2

/-- The vectors of the plane across a ribbon other than `0` are framings. -/
theorem linearIndependent_across {T : ℝ × ℝ × ℝ} (hT : 0 < T.2.1 ^ 2 + T.2.2 ^ 2) (φ : ℝ) :
    LinearIndependent ℝ
      ![T, Real.cos φ • ((1, 0, 0) : ℝ × ℝ × ℝ) + Real.sin φ • sideways T] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simp only [sideways, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a = 0 := (mul_eq_zero.1 (by linear_combination T.2.1 * h2 + T.2.2 * h3 :
    a * (T.2.1 ^ 2 + T.2.2 ^ 2) = 0)).resolve_right hT.ne'
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have hs : Real.sin φ * (T.2.1 ^ 2 + T.2.2 ^ 2) = 0 := (mul_eq_zero.1
    (by linear_combination T.2.2 * h2 - T.2.1 * h3 :
      b * (Real.sin φ * (T.2.1 ^ 2 + T.2.2 ^ 2)) = 0)).resolve_left hb
  have hs' := (mul_eq_zero.1 hs).resolve_right hT.ne'
  have hc : Real.cos φ = 0 := (mul_eq_zero.1
    (by linear_combination h1 : b * Real.cos φ = 0)).resolve_left hb
  simpa [hs', hc] using Real.sin_sq_add_cos_sq φ

/-- A framing with a place across the ribbon other than the origin is independent of the
velocity. -/
theorem linearIndependent_of_depthCoord_ne_zero {T ν : ℝ × ℝ × ℝ} (h : depthCoord T ν ≠ 0) :
    LinearIndependent ℝ ![T, ν] := by
  refine LinearIndependent.pair_iff.2 fun a b e => ?_
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hb : b = 0 := by
    by_contra hb
    refine h (Complex.ext ?_ ?_)
    · refine (mul_eq_zero.1 (?_ : b * (depthCoord T ν).re = 0)).resolve_left hb
      rw [re_depthCoord]
      linear_combination (T.2.1 ^ 2 + T.2.2 ^ 2) * e1 - T.1 * T.2.1 * e2 - T.1 * T.2.2 * e3
    · refine (mul_eq_zero.1 (?_ : b * (depthCoord T ν).im = 0)).resolve_left hb
      rw [im_depthCoord]
      linear_combination T.2.2 * e2 - T.2.1 * e3
  subst hb
  refine ⟨by_contra fun ha => h ?_, rfl⟩
  simp only [zero_mul, add_zero] at e1 e2 e3
  have h1 := (mul_eq_zero.1 e1).resolve_left ha
  have h2 := (mul_eq_zero.1 e2).resolve_left ha
  have h3 := (mul_eq_zero.1 e3).resolve_left ha
  refine Complex.ext ?_ ?_ <;> simp [re_depthCoord, im_depthCoord, h1, h2, h3]

/-- A curve in the punctured plane which is first not above the axis and then does not meet its
negative half omits a ray in the second quarter. -/
theorem exists_negativeRay {z : ℝ → ℂ} (hz : Continuous z) {a m b : ℝ}
    (hne : ∀ s ∈ Icc a b, z s ≠ 0) (h1 : ∀ s ∈ Icc a m, (z s).im ≤ 0)
    (h2 : ∀ s ∈ Icc m b, (z s).im = 0 → 0 < (z s).re) :
    ∃ k < 0, ∀ s ∈ Icc a b, (z s).im = k * (z s).re → 0 < (z s).re := by
  have hre := Complex.continuous_re.comp hz
  set S := Icc m b ∩ {s | (z s).re ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hre continuous_const)
  have hpos : ∀ s, (0 : ℝ) < 1 + |(z s).re| := fun s =>
    add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > 0, ∀ s ∈ S, μ * (1 + |(z s).re|) ≤ |(z s).im| := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [h]; exact notMem_empty x)⟩
    obtain ⟨s₀, hs₀, hmin⟩ := hS.exists_isMinOn h
      (((Complex.continuous_im.comp hz).abs.div (continuous_const.add hre.abs)
        fun s => (hpos s).ne').continuousOn)
    exact ⟨_, div_pos (abs_pos.2 fun h0 => (h2 s₀ hs₀.1 h0).not_ge hs₀.2) (hpos s₀),
      fun s hs => (le_div_iff₀ (hpos s)).1 (hmin hs)⟩
  refine ⟨-(μ / 2), by linarith, fun s hs him => lt_of_not_ge fun hle => ?_⟩
  rcases le_or_gt m s with h | h
  · have h3 := hμ s ⟨⟨h, hs.2⟩, hle⟩
    rw [him, abs_mul, abs_neg, abs_of_pos (half_pos hμ0)] at h3
    nlinarith [abs_nonneg (z s).re]
  · have h3 := h1 s ⟨hs.1, h.le⟩
    rw [him] at h3
    have h4 : (z s).re = 0 := by nlinarith
    exact hne s hs (Complex.ext h4 (by simp [him, h4]))

/-- **The smooth angle.** A smooth curve in the punctured plane which on `[0, 1]` does not meet
the ray through `(-1, -k)` has there a smooth angle, which is `0` where the point is positive and
which is the argument where the real part is positive. -/
theorem exists_depthAngle {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, z s ≠ 0) {k : ℝ}
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, (z s).im = k * (z s).re → 0 < (z s).re) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ s ∈ Icc (0 : ℝ) 1,
      Real.cos (Φ s) = (z s).re / ‖z s‖ ∧ Real.sin (Φ s) = (z s).im / ‖z s‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < (z s).re → Φ s = Complex.arg (z s) := by
  set c : ℂ := ⟨1, -k⟩
  set U : Set ℝ := {s | z s * c ∈ Complex.slitPlane}
  have hw : Continuous fun s => z s * c := hz.continuous.mul continuous_const
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage hw
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ U := fun s hs => by
    simp only [U, mem_ofPred_eq, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, c]
    refine or_iff_not_imp_right.2 fun h => ?_
    have him : (z s).im = k * (z s).re := by linarith [not_not.1 h]
    have := mul_pos (hk s hs him) (show (0 : ℝ) < 1 + k ^ 2 by positivity)
    rw [him]
    linarith
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hslit)
  refine ⟨fun s => χ s * (Complex.arg (z s * c) - Complex.arg c), ?_, fun s hs => ?_,
    fun s hs hre => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : s ∈ U
    · have h1 : ContDiffAt ℝ ∞ (fun s => z s * c) s := (hz.mul contDiff_const).contDiffAt
      have h2 : ContDiffAt ℝ ∞ Complex.log (z s * c) :=
        (Complex.contDiffAt_log hs).restrict_scalars ℝ
      have hlog : ContDiffAt ℝ ∞ (fun s => (Complex.log (z s * c)).im) s :=
        Complex.imCLM.contDiff.contDiffAt.comp s (ContDiffAt.comp (g := Complex.log) s h2 h1)
      simp only [Complex.log_im] at hlog
      exact hχ.contDiffAt.mul (hlog.sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 s hs] with t ht
      rw [ht, zero_mul]
  · have hc : c ≠ 0 := fun h => one_ne_zero (congrArg Complex.re h : (1 : ℝ) = 0)
    have hwne : z s * c ≠ 0 := mul_ne_zero (hne s hs) hc
    have hn := norm_ne_zero_iff.2 (hne s hs)
    have hcn := norm_ne_zero_iff.2 hc
    have hsq : ‖c‖ ^ 2 = 1 + k ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [c]
      ring
    have hc1 : c.re = 1 := rfl
    have hc2 : c.im = -k := rfl
    beta_reduce
    rw [(hχ1 s hs).self_of_nhds, one_mul, Real.cos_sub, Real.sin_sub, Complex.cos_arg hwne,
      Complex.cos_arg hc, Complex.sin_arg, Complex.sin_arg, norm_mul, Complex.mul_re,
      Complex.mul_im, hc1, hc2]
    constructor <;> field_simp <;> rw [hsq] <;> ring
  · show χ s * _ = _
    rw [(hχ1 s hs).self_of_nhds, one_mul,
      Complex.arg_mul (hne s hs) (fun h => one_ne_zero (congrArg Complex.re h : (1 : ℝ) = 0))]
    · ring
    · have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre))
      have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
        (.inl (show 0 < c.re from one_pos)))
      exact ⟨by linarith, by linarith⟩

/-- The argument is smooth along a smooth curve off the negative real axis. -/
theorem contDiffAt_arg_comp {z : ℝ → ℂ} {s : ℝ} (hz : ContDiffAt ℝ ∞ z s)
    (hs : z s ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (fun s => Complex.arg (z s)) s := by
  have h2 : ContDiffAt ℝ ∞ Complex.log (z s) := (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have h := Complex.imCLM.contDiff.contDiffAt.comp s (ContDiffAt.comp (g := Complex.log) s h2 hz)
  simpa [Function.comp_def, Complex.log_im] using h

/-- **The smooth angle with one passage through the back.** A smooth curve in the punctured plane
which on `[a, b]`, with ends strictly on one side of the real axis, does not meet the positive
half of that axis and which elsewhere on `[0, 1]` does not meet its negative half has a smooth
angle, which is the argument outside `[a, b]`. -/
theorem exists_depthAngle_passage {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, z s ≠ 0) {a b : ℝ} (hside : 0 < (z a).im * (z b).im)
    (hin : ∀ s ∈ Icc a b, (z s).im = 0 → (z s).re < 0)
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc a b → (z s).im = 0 → 0 < (z s).re) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ s ∈ Icc (0 : ℝ) 1,
      Real.cos (Φ s) = (z s).re / ‖z s‖ ∧ Real.sin (Φ s) = (z s).im / ‖z s‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc a b → Φ s = Complex.arg (z s) := by
  classical
  set δ : ℝ := if 0 < (z a).im then Real.pi else -Real.pi
  have hend : ∀ e : ℝ, e = a ∨ e = b → (z e).im ≠ 0 ∧
      ∀ᶠ t in 𝓝 e, Complex.arg (-z t) + δ = Complex.arg (z t) := by
    intro e he
    have hcim := Complex.continuous_im.comp hz.continuous
    rcases lt_trichotomy (z e).im 0 with h | h | h
    · have ha : ¬ 0 < (z a).im := by
        rcases he with rfl | rfl
        · exact h.le.not_gt
        · exact fun ha => (mul_neg_of_pos_of_neg ha h).not_gt hside
      refine ⟨h.ne, (hcim.continuousAt.eventually (gt_mem_nhds h)).mono fun t ht => ?_⟩
      simp only [δ, if_neg ha, Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (z t).im < 0 from ht),
        add_neg_cancel_right]
    · rcases he with rfl | rfl <;> simp [h] at hside
    · have ha : 0 < (z a).im := by
        rcases he with rfl | rfl
        · exact h
        · exact pos_of_mul_pos_left hside h.le
      refine ⟨h.ne', (hcim.continuousAt.eventually (lt_mem_nhds h)).mono fun t ht => ?_⟩
      simp only [δ, if_pos ha, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < (z t).im from ht),
        sub_add_cancel]
  set f : ℝ → ℝ := fun s =>
    if s ∈ Icc a b then Complex.arg (-z s) + δ else Complex.arg (z s)
  set U : Set ℝ := interior {s | ContDiffAt ℝ ∞ f s}
  have hU : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ U := by
    intro s hs
    refine mem_interior_iff_mem_nhds.2 ?_
    have hnear : (z s).im ≠ 0 → (∀ᶠ t in 𝓝 s, Complex.arg (-z t) + δ = Complex.arg (z t)) →
        {s | ContDiffAt ℝ ∞ f s} ∈ 𝓝 s := fun h0 hev => by
      have hs' : ∀ᶠ t in 𝓝 s, z t ∈ Complex.slitPlane :=
        hz.continuous.continuousAt.eventually
          (Complex.isOpen_slitPlane.mem_nhds (Complex.mem_slitPlane_iff.2 (Or.inr h0)))
      filter_upwards [hev.eventually_nhds, hs'] with t ht hslit
      refine (contDiffAt_arg_comp hz.contDiffAt hslit).congr_of_eventuallyEq (ht.mono fun u hu => ?_)
      simp only [f]
      split_ifs
      exacts [hu, rfl]
    by_cases hab : s ∈ Icc a b
    · rcases hab.1.eq_or_lt with rfl | ha
      · exact hnear (hend _ (Or.inl rfl)).1 (hend _ (Or.inl rfl)).2
      rcases hab.2.eq_or_lt with rfl | hb
      · exact hnear (hend _ (Or.inr rfl)).1 (hend _ (Or.inr rfl)).2
      have hs' : -z s ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, Left.neg_pos_iff, neg_ne_zero]
        exact or_iff_not_imp_right.2 fun h => hin s hab (not_not.1 h)
      filter_upwards [Ioo_mem_nhds ha hb, hz.continuous.neg.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hs')] with t ht hslit
      refine ((contDiffAt_arg_comp hz.neg.contDiffAt hslit).add (contDiffAt_const (c := δ))).congr_of_eventuallyEq
        ((eventually_mem_set.2 (isOpen_Ioo.mem_nhds ht)).mono fun u hu => ?_)
      simp only [f, if_pos (Ioo_subset_Icc_self hu)]
    · have hs' : z s ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        exact or_iff_not_imp_right.2 fun h => hout s hs hab (not_not.1 h)
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hab, hz.continuous.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hs')] with t ht hslit
      refine (contDiffAt_arg_comp hz.contDiffAt hslit).congr_of_eventuallyEq
        ((eventually_mem_set.2 (isClosed_Icc.isOpen_compl.mem_nhds ht)).mono fun u hu => ?_)
      simp only [f, if_neg hu]
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hU)
  refine ⟨fun s => χ s * f s, ?_, fun s hs => ?_, fun s hs hab => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : s ∈ U
    · exact hχ.contDiffAt.mul (interior_subset hs : s ∈ {s | ContDiffAt ℝ ∞ f s})
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 s hs] with t ht
      rw [ht, zero_mul]
  · beta_reduce
    rw [(hχ1 s hs).self_of_nhds, one_mul]
    by_cases hab : s ∈ Icc a b
    · have hne' : -z s ≠ 0 := neg_ne_zero.2 (hne s hs)
      have hc : Real.cos δ = -1 ∧ Real.sin δ = 0 := by
        simp only [δ]
        split_ifs <;> simp
      simp only [f, if_pos hab, Real.cos_add, Real.sin_add, hc, Complex.cos_arg hne',
        Complex.sin_arg, Complex.neg_re, Complex.neg_im, norm_neg]
      constructor <;> ring
    · simp only [f, if_neg hab, Complex.cos_arg (hne s hs), Complex.sin_arg, and_self]
  · beta_reduce
    rw [(hχ1 s hs).self_of_nhds, one_mul]
    simp only [f, if_neg hab]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- At a leg of a coupon in a plane of constant depth the velocity has no depth, and the depth of
a framing is positive when that of the direction of depth is. -/
theorem isLegAt_depth {γ ν ν' : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    (hflat : ∀ v, (fderiv ℝ κ (x, level top) v).1 = 0) (h : IsLegAt γ ν κ e top x)
    (h' : IsLegAt γ (fun _ => (1, 0, 0)) κ e top x) :
    (deriv γ (level e)).1 = 0 ∧ 0 < (ν (level e)).1 ∧
      (0 < (ν' (level e)).1 → IsLegAt γ ν' κ e top x) := by
  obtain ⟨hp, ⟨a, b, hb, hd⟩, hdet⟩ := h
  have hM := h'.2.2
  simp only [det3, hflat, mul_zero, zero_mul, zero_sub, sub_zero] at hdet hM
  have he := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hd
  simp only [Prod.smul_fst, Prod.fst_add, hflat, smul_eq_mul, mul_zero, add_zero] at he
  refine ⟨(mul_eq_zero.1 he).resolve_left (by cases e <;> simp [outward]), by nlinarith,
    fun hν => ⟨hp, ⟨a, b, hb, hd⟩, ?_⟩⟩
  simp only [det3, hflat, zero_mul, zero_sub]
  nlinarith

/-- At a free end the framing points to the depth if that framing makes a diagram of the data. -/
theorem eventually_framing_eq_depth {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), D.framing b.1 s = (1, 0, 0) := by
  obtain ⟨t, a, ha, -, -, hp, hv, hev⟩ := D.free_end b hb
  obtain ⟨t', a', ha', -, -, hp', hv', -⟩ := (D'.ofShape _ hD').free_end b hb
  have hpp := hp.symm.trans hp'
  simp only [Prod.mk.injEq] at hpp
  obtain ⟨hp1, hp2, hlev⟩ := hpp
  obtain rfl : t = t' := by cases t <;> cases t' <;> simp [level] at hlev ⊢
  obtain rfl : a = a' := by
    cases t
    · exact A.position_injective a ha a' ha' (Prod.ext hp1 hp2)
    · exact B.position_injective a ha a' ha' (Prod.ext hp1 hp2)
  filter_upwards [hev] with s hs using hs.2.2.trans (hv.trans hv'.symm)

/-- At a leg of a coupon in a plane of constant depth the velocity has no depth and the framing
has a positive one, if the direction of depth makes a diagram of the data. -/
theorem depth_at_leg {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    (hflat : ∀ c, ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ (D.plaque c) q v).1 = 0)
    (c : Fin D.graph.coupons) (top : Bool) : ∃ xs : List ℝ, xs.SortedLT ∧
      (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂ (fun b x =>
        (deriv (D.strand b.1) (level b.2)).1 = 0 ∧ 0 < (D.framing b.1 (level b.2)).1 ∧
          ∀ ν : ℝ → ℝ × ℝ × ℝ, 0 < (ν (level b.2)).1 →
            IsLegAt (D.strand b.1) ν (D.plaque c) b.2 top x) (D.graph.legs c top) xs := by
  obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
  obtain ⟨xs', -, h2', h3'⟩ := (D'.ofShape _ hD').legs_attached c top
  refine ⟨xs, h1, h2, List.forall₂_iff_get.2
    ⟨(List.forall₂_iff_get.1 h3).1, fun i hi hi' => ?_⟩⟩
  have hl := (List.forall₂_iff_get.1 h3).2 i hi hi'
  have hl' := (List.forall₂_iff_get.1 h3').2 i hi ((List.forall₂_iff_get.1 h3').1 ▸ hi)
  have hmem : ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 → (y, level top) ∈ unitSquare := fun y hy =>
    ⟨⟨hy.1.le, hy.2.le⟩, by cases top <;> simp [level]⟩
  have hq := hmem _ (h2 _ (List.get_mem xs ⟨i, hi'⟩))
  have hx := congrArg Prod.fst (D.plaque_injective c c _ _ hq
    (hmem _ (h2' _ (List.get_mem xs' _))) (hl.1.symm.trans hl'.1)).2
  dsimp only at hx
  rw [← hx] at hl'
  exact ⟨(isLegAt_depth (ν' := fun _ => (1, 0, 0)) (hflat c _ hq) hl hl').1,
    (isLegAt_depth (ν' := fun _ => (1, 0, 0)) (hflat c _ hq) hl hl').2.1,
    fun ν => (isLegAt_depth (ν' := ν) (hflat c _ hq) hl hl').2.2⟩

/-- **The turned diagrams.** Framings turned from the direction of depth by angles which vanish
near the free ends and are smaller than a right angle at the legs make a diagram. -/
theorem exists_turned {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    (hann : ∀ r, D.graph.annular r = false)
    (hflat : ∀ c, ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ (D.plaque c) q v).1 = 0)
    {ψ : Fin D.graph.ribbons → ℝ → ℝ} (hψ : ∀ r, ContDiff ℝ ∞ (ψ r))
    (hfree : ∀ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b →
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), ψ b.1 s = 0)
    (hleg : ∀ c top, ∀ b ∈ D.graph.legs c top, |ψ b.1 (level b.2)| < Real.pi / 2) :
    ∃ G : Diagram A B, G.shape = Shape.mk D.graph D.colouring D.strand
      (fun r s => Real.cos (ψ r s) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (ψ r s) • sideways (deriv (D.strand r) s)) D.plaque :=
  ⟨{ D with
      framing := fun r s => Real.cos (ψ r s) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (ψ r s) • sideways (deriv (D.strand r) s)
      framing_contDiff := fun r => by
        have h1 := (contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2
        have h2 := hψ r
        unfold sideways
        fun_prop
      framing_independent := fun r s hs => linearIndependent_across
        (sq_add_sq_pos_of_independent ((D'.ofShape _ hD').framing_independent r s hs)) _
      annular_periodic := fun r hr => absurd hr (by simp [hann r])
      legs_attached := fun c top => by
        obtain ⟨xs, h1, h2, h3⟩ := depth_at_leg hD' hflat c top
        refine ⟨xs, h1, h2, List.forall₂_iff_get.2
          ⟨(List.forall₂_iff_get.1 h3).1, fun i hi hi' => ?_⟩⟩
        refine ((List.forall₂_iff_get.1 h3).2 i hi hi').2.2 _ ?_
        simpa [sideways] using Real.cos_pos_of_mem_Ioo
          (abs_lt.1 (hleg c top _ (List.get_mem _ ⟨i, hi⟩)))
      free_end := fun b hb => by
        obtain ⟨t, a, ha, hc, hd, hp, hv, hev⟩ := D.free_end b hb
        have hl : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
        have h0 : ψ b.1 (level b.2) = 0 := (hfree b hb).self_of_nhdsWithin hl
        have he := (eventually_framing_eq_depth hD' hb).self_of_nhdsWithin hl
        refine ⟨t, a, ha, hc, hd, hp, ?_, ?_⟩
        · rw [← hv, he]
          simp [h0]
        · filter_upwards [hev, hfree b hb] with s hs hψ0
          refine ⟨hs.1, hs.2.1, ?_⟩
          simp [h0, hψ0] }, rfl⟩

/-- Changing framings by positive factors and multiples of the velocities does not change the
figure. -/
theorem figure_eq_of_framing {D G : Diagram A B} {ν : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hG : G.shape = Shape.mk D.graph D.colouring D.strand ν D.plaque)
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ∃ ρ : ℝ,
      ν r s = β • D.framing r s + ρ • deriv (D.strand r) s) :
    G.figure = D.figure := by
  rw [← G.ofShape_eq _ hG]
  refine Prod.ext (Set.ext fun w => ?_) rfl
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, hβ, ρ, e⟩ := h r s hs
    refine ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ, b * ρ + c, ?_⟩
    dsimp only [ofShape, Shape.mk, Shape.framing, Shape.strand, Shape.graph, Shape.colouring]
    rw [e]
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, hβ, ρ, e⟩ := h r s hs
    refine ⟨r, s, hs, a, ha, b / β, div_pos hb hβ, c - b / β * ρ, ?_⟩
    dsimp only [ofShape, Shape.mk, Shape.framing, Shape.strand, Shape.graph, Shape.colouring]
    rw [e]
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hβ.ne', add_assoc, ← add_smul,
      add_sub_cancel]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Turning the framings by a smooth angle.** Let the coupons of a diagram lie in planes of
constant depth and let the same data with all framings `(1, 0, 0)` form a diagram. If on each
ribbon the place of the framing across the ribbon has a smooth angle, which is its argument near
the ends where its real part is positive, then the two diagrams have the same value. -/
theorem presentedVal_eq_of_depthAngle (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    (hann : ∀ r, D.graph.annular r = false)
    (hflat : ∀ c, ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ (D.plaque c) q v).1 = 0)
    (hangle : ∀ r, ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ s ∈ Icc (0 : ℝ) 1,
      Real.cos (Φ s) = (depthCoord (deriv (D.strand r) s) (D.framing r s)).re /
          ‖depthCoord (deriv (D.strand r) s) (D.framing r s)‖ ∧
        Real.sin (Φ s) = (depthCoord (deriv (D.strand r) s) (D.framing r s)).im /
          ‖depthCoord (deriv (D.strand r) s) (D.framing r s)‖) ∧
      ∀ e : Bool, ∀ᶠ s in 𝓝[Icc 0 1] (level e),
        0 < (depthCoord (deriv (D.strand r) s) (D.framing r s)).re →
          Φ s = Complex.arg (depthCoord (deriv (D.strand r) s) (D.framing r s))) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  have hq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < (deriv (D.strand r) s).2.1 ^ 2 + (deriv (D.strand r) s).2.2 ^ 2 := fun r s hs =>
    sq_add_sq_pos_of_independent ((D'.ofShape _ hD').framing_independent r s hs)
  have hne : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      depthCoord (deriv (D.strand r) s) (D.framing r s) ≠ 0 :=
    fun r s hs => depthCoord_ne_zero (hq r s hs) (D.framing_independent r s hs)
  have hdT : ∀ r, ContDiff ℝ ∞ (deriv (D.strand r)) := fun r =>
    (contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2
  choose Φ hΦ hcs harg using hangle
  -- the angle vanishes near the free ends and is smaller than a right angle at the legs
  have hfree : ∀ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b →
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), Φ b.1 s = 0 := fun b hb => by
    filter_upwards [eventually_framing_eq_depth hD' hb, harg b.1 b.2, self_mem_nhdsWithin]
      with s hν harg' hs
    have hre : (depthCoord (deriv (D.strand b.1) s) (D.framing b.1 s)).re =
        (deriv (D.strand b.1) s).2.1 ^ 2 + (deriv (D.strand b.1) s).2.2 ^ 2 := by
      simp [re_depthCoord, hν]
    rw [harg' (hre ▸ hq b.1 s hs), Complex.arg_eq_zero_iff]
    exact ⟨hre ▸ (hq b.1 s hs).le, by simp [im_depthCoord, hν]⟩
  have hleg : ∀ c top, ∀ b ∈ D.graph.legs c top, |Φ b.1 (level b.2)| < Real.pi / 2 := by
    intro c top b hb
    obtain ⟨xs, -, -, h3⟩ := depth_at_leg hD' hflat c top
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.1 hb
    obtain ⟨hT, hν, -⟩ := (List.forall₂_iff_get.1 h3).2 i hi
      ((List.forall₂_iff_get.1 h3).1 ▸ hi)
    set b := (D.graph.legs c top).get ⟨i, hi⟩
    have hs : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
    have hre : 0 < (depthCoord (deriv (D.strand b.1) (level b.2))
        (D.framing b.1 (level b.2))).re := by
      rw [re_depthCoord, hT, zero_mul, sub_zero]
      exact mul_pos hν (hq b.1 _ hs)
    rw [(harg b.1 b.2).self_of_nhdsWithin hs hre]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre)
  set p : ℝ → ℝ := smoothStep 0 1
  have hp : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hp0 : p 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hp1 : p 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ G : Diagram A B,
      G.shape = Shape.mk D.graph D.colouring D.strand (fun r s =>
        Real.cos (u * Φ r s) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          Real.sin (u * Φ r s) • sideways (deriv (D.strand r) s)) D.plaque := fun u hu =>
    exists_turned hD' hann hflat (fun r => contDiff_const.mul (hΦ r))
      (fun b hb => (hfree b hb).mono fun s h => by rw [h, mul_zero]) fun c top b hb => by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (hleg c top b hb)
  let F : Diagram.Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r w => D.strand r w.2
      framing := fun r w => Real.cos (p w.1 * Φ r w.2) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (p w.1 * Φ r w.2) • sideways (deriv (D.strand r) w.2)
      plaque := fun c w => D.plaque c w.2
      strand_contDiffOn := fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
      framing_contDiffOn := fun r => by
        have h1 := hdT r
        have h2 := hΦ r
        have h3 : ContDiff ℝ ∞ p := contDiff_smoothStep 0 1
        unfold sideways
        exact ContDiff.contDiffOn (by fun_prop)
      plaque_contDiffOn := fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn
      exists_diagram := fun t _ => hex (p t) (hp t) }
  have e0 : D' = F.diagram 0 (mem_univ _) := F.eq_diagram _ (hD'.trans (by
    simp only [F, Family.shapeAt, hp0, zero_mul, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero]))
  rw [e0]
  -- at the end only a positive factor and a multiple of the velocity are left
  have hturn : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ∃ ρ : ℝ,
      Real.cos (p 1 * Φ r s) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (p 1 * Φ r s) • sideways (deriv (D.strand r) s) =
      β • D.framing r s + ρ • deriv (D.strand r) s := fun r s hs => by
    refine ⟨_, div_pos (hq r s hs) (norm_pos_iff.2 (hne r s hs)),
      -((deriv (D.strand r) s).2.1 * (D.framing r s).2.1 +
        (deriv (D.strand r) s).2.2 * (D.framing r s).2.2) /
          ‖depthCoord (deriv (D.strand r) s) (D.framing r s)‖, ?_⟩
    simp only [hp1, one_mul, (hcs r s hs).1, (hcs r s hs).2, div_eq_inv_mul, mul_smul,
      ← smul_add, smul_eq_depthCoord, neg_smul, add_neg_cancel_right]
  have hfig : (F.diagram 1 (mem_univ _)).figure = D.figure :=
    figure_eq_of_framing (ν := fun r s => Real.cos (p 1 * Φ r s) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      Real.sin (p 1 * Φ r s) • sideways (deriv (D.strand r) s))
      (F.shape_diagram 1 (mem_univ _)) hturn
  rw [← presentedVal_eq_of_figure_eq hθ hA hB hfig]
  exact Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ hann 1 0
    (mem_univ _) (mem_univ _)

/-- **Turning the framings towards the depth.** Let the coupons of a diagram lie in planes of
constant depth and let the same data with all framings `(1, 0, 0)` form a diagram. If on each
ribbon the place of the framing across the ribbon omits a ray with negative real part, then the
two diagrams have the same value. -/
theorem presentedVal_eq_of_depthFramed (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    (hann : ∀ r, D.graph.annular r = false)
    (hflat : ∀ c, ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ (D.plaque c) q v).1 = 0)
    (homit : ∀ r, ∃ k : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      (depthCoord (deriv (D.strand r) s) (D.framing r s)).im =
          k * (depthCoord (deriv (D.strand r) s) (D.framing r s)).re →
        0 < (depthCoord (deriv (D.strand r) s) (D.framing r s)).re) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  refine presentedVal_eq_of_depthAngle hθ hA hB hD' hann hflat fun r => ?_
  obtain ⟨k, hk⟩ := homit r
  obtain ⟨Φ, hΦ, hcs, harg⟩ := exists_depthAngle (contDiff_depthCoord
    (contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2 (D.framing_contDiff r))
    (fun s hs => depthCoord_ne_zero (sq_add_sq_pos_of_independent
      ((D'.ofShape _ hD').framing_independent r s hs)) (D.framing_independent r s hs)) hk
  exact ⟨Φ, hΦ, hcs, fun e => eventually_nhdsWithin_of_forall harg⟩

/-- **Turning with one passage through the back.** As above, if on each ribbon the place across
does not meet the negative real axis outside an interval `[a, b]` off the ends, and on it not the
positive one, and its values at `a` and `b` are strictly on the same side of the axis, or does not
meet the negative real axis at all. -/
theorem presentedVal_eq_of_depthPassage (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) {D D' : Diagram A B}
    (hD' : D'.shape = Shape.mk D.graph D.colouring D.strand (fun _ _ => (1, 0, 0)) D.plaque)
    (hann : ∀ r, D.graph.annular r = false)
    (hflat : ∀ c, ∀ q ∈ unitSquare, ∀ v, (fderiv ℝ (D.plaque c) q v).1 = 0)
    (hpass : ∀ r, (∀ s ∈ Icc (0 : ℝ) 1,
        (depthCoord (deriv (D.strand r) s) (D.framing r s)).im = 0 →
          0 < (depthCoord (deriv (D.strand r) s) (D.framing r s)).re) ∨
      ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
        0 < (depthCoord (deriv (D.strand r) a) (D.framing r a)).im *
          (depthCoord (deriv (D.strand r) b) (D.framing r b)).im ∧
        (∀ s ∈ Icc a b, (depthCoord (deriv (D.strand r) s) (D.framing r s)).im = 0 →
          (depthCoord (deriv (D.strand r) s) (D.framing r s)).re < 0) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc a b →
          (depthCoord (deriv (D.strand r) s) (D.framing r s)).im = 0 →
            0 < (depthCoord (deriv (D.strand r) s) (D.framing r s)).re) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  refine presentedVal_eq_of_depthAngle hθ hA hB hD' hann hflat fun r => ?_
  have hz := contDiff_depthCoord (contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2
    (D.framing_contDiff r)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, depthCoord (deriv (D.strand r) s) (D.framing r s) ≠ 0 :=
    fun s hs => depthCoord_ne_zero (sq_add_sq_pos_of_independent
      ((D'.ofShape _ hD').framing_independent r s hs)) (D.framing_independent r s hs)
  rcases hpass r with h | ⟨a, b, ha, hb, hside, hin, hout⟩
  · obtain ⟨Φ, hΦ, hcs, harg⟩ := exists_depthAngle hz hne (k := 0) fun s hs him =>
      h s hs (him.trans (zero_mul _))
    exact ⟨Φ, hΦ, hcs, fun e => eventually_nhdsWithin_of_forall harg⟩
  · obtain ⟨Φ, hΦ, hcs, harg⟩ := exists_depthAngle_passage hz hne hside hin hout
    refine ⟨Φ, hΦ, hcs, fun e => ?_⟩
    have he : level e ∉ Icc a b := by
      cases e <;> simp [level] <;> intros <;> linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds he),
      self_mem_nhdsWithin] with s hab hs _
    exact harg s hs hab

end DefectTQFT.FRS

end
