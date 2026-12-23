/-
Surgery along the ring with framing one gives the cube back.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurgeryExamples

/-!
# Blowing down the ring of framing one

Outside the tube of the ring the disc which it bounds can be cut and twisted once.  This carries
the parallel of framing one to a meridian of the ring, so the cube without the tube, glued to a
solid torus along these parallels, is the cube again.

## Main definitions

* `FiniteTypeFoundations.ringTwistTube`: the tube of framing one.
* `FiniteTypeFoundations.discTwist`: the twist.
* `FiniteTypeFoundations.blowDownTorus`: the new solid torus.
-/

open Set Topology Metric
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The tube of the ring with framing one. -/
def ringTwistTube (p : ℝ × ℂ) : Space :=
  ringTube (p.1, (Circle.exp (2 * Real.pi * p.1) : ℂ) * p.2)

/-- The rotation by the angle `a` about the second axis. -/
def turnAxis (a : ℝ) (q : Space) : Space :=
  !₂[q 0 * Real.cos a - q 2 * Real.sin a, q 1, q 0 * Real.sin a + q 2 * Real.cos a]

/-- The twist along the disc of the ring: inside the cylinder over it the rotation goes from none
to a full turn as the depth crosses the tube. -/
def discTwist (q : Space) : Space :=
  if q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 4 then turnAxis (2 * Real.arccos (-(12 * q 1))) q else q

/-- The solid torus which replaces the tube. -/
def blowDownTorus (p : Circle × closedBall (0 : ℂ) 1) : Space :=
  ringGlue (p.1⁻¹ * Circle.exp (Real.arccos ((p.1 : ℂ) * (p.2 : ℂ)).re),
    ⟨(p.1 : ℂ) * (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 p.2.2⟩)

theorem turnAxis_radius (a : ℝ) (q : Space) :
    turnAxis a q 0 ^ 2 + turnAxis a q 2 ^ 2 = q 0 ^ 2 + q 2 ^ 2 ∧ turnAxis a q 1 = q 1 := by
  refine ⟨?_, by simp [turnAxis]⟩
  simp [turnAxis]
  linear_combination (q 0 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq a

theorem turnAxis_neg (a : ℝ) (q : Space) : turnAxis (-a) (turnAxis a q) = q := by
  refine PiLp.ext fun k => ?_
  fin_cases k
  · simp [turnAxis]
    linear_combination q 0 * Real.sin_sq_add_cos_sq a
  · simp [turnAxis]
  · simp [turnAxis]
    linear_combination q 2 * Real.sin_sq_add_cos_sq a

theorem turnAxis_ringGlue (a : ℝ) (u : Circle) (v : closedBall (0 : ℂ) 1) :
    turnAxis a (ringGlue (u, v)) = ringGlue (Circle.exp a * u, v) := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;>
    simp [turnAxis, ringGlue, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- The coordinate about the ring is a twelfth of the disc coordinate of its tube. -/
theorem ringCoord_ringGlue (u : Circle) (v : closedBall (0 : ℂ) 1) :
    ringCoord (ringGlue (u, v)) = (v : ℂ) / 12 := by
  have hv := abs_le.1 ((Complex.abs_im_le_norm (v : ℂ)).trans (mem_closedBall_zero_iff.1 v.2))
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  simp only [ringCoord, ringGlue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show ((1 / 2 + (v : ℂ).im / 12) * (u : ℂ).re) ^ 2 +
      ((1 / 2 + (v : ℂ).im / 12) * (u : ℂ).im) ^ 2 = (1 / 2 + (v : ℂ).im / 12) ^ 2 by
    linear_combination (1 / 2 + (v : ℂ).im / 12) ^ 2 * hu, Real.sqrt_sq (by linarith)]
  apply Complex.ext <;> simp

/-- A point near the ring is a point of its tube. -/
theorem exists_ringGlue {q : Space} (h : ‖ringCoord q‖ ≤ 1 / 12) :
    ∃ p, ringGlue p = q ∧ ((p.2 : closedBall (0 : ℂ) 1) : ℂ) = 12 * ringCoord q := by
  have hv : 12 * ringCoord q ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith
  have him : |√(q 0 ^ 2 + q 2 ^ 2) - 1 / 2| ≤ 1 / 12 := by
    simpa [ringCoord] using (Complex.abs_im_le_norm _).trans h
  set z : ℂ := ⟨q 0, q 2⟩ with hzdef
  have hz : ‖z‖ = √(q 0 ^ 2 + q 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two]
  have hz0 : z ≠ 0 := fun e => by
    rw [e, norm_zero] at hz
    rw [← hz] at him
    norm_num at him
  refine ⟨(Circle.exp z.arg, ⟨_, hv⟩), PiLp.ext fun k => ?_, rfl⟩
  have hr : 1 / 2 + (12 * ringCoord q).im / 12 = ‖z‖ := by
    rw [hz]
    simp [ringCoord]
  fin_cases k
  · show (1 / 2 + (12 * ringCoord q).im / 12) * (Circle.exp z.arg : ℂ).re = _
    rw [hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.norm_mul_cos_arg]
    rfl
  · simp [ringGlue, ringCoord]
    ring
  · show (1 / 2 + (12 * ringCoord q).im / 12) * (Circle.exp z.arg : ℂ).im = _
    rw [hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.norm_mul_sin_arg]
    rfl

theorem ringTwistTube_eq (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ringTwistTube (t, w) = ringGlue (Circle.exp (2 * Real.pi * t),
      ⟨(Circle.exp (2 * Real.pi * t) : ℂ) * w, by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]; exact hw⟩) := by
  rw [ringGlue_exp]
  rfl

/-- The open tube is the set of points at distance less than a twelfth from the ring. -/
theorem mem_openRingTube_iff (q : Space) :
    q ∈ ringTwistTube '' {p | ‖p.2‖ < 1} ↔ ‖ringCoord q‖ < 1 / 12 := by
  constructor
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    rw [ringTwistTube_eq t w (le_of_lt hw), ringCoord_ringGlue, norm_div, Complex.norm_ofNat,
      norm_mul, Circle.norm_coe, one_mul]
    simp only [mem_ofPred_eq] at hw
    linarith
  · intro h
    obtain ⟨⟨u, v⟩, rfl, hv⟩ := exists_ringGlue h.le
    obtain ⟨s, rfl⟩ := Function.LeftInverse.surjective Circle.exp_arg u
    have hs : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
    have hlt : ‖(v : ℂ)‖ < 1 := by
      rw [show (v : ℂ) = 12 * ringCoord (ringGlue (Circle.exp s, v)) from hv, norm_mul,
        Complex.norm_ofNat]
      linarith
    refine ⟨(s / (2 * Real.pi), (Circle.exp s : ℂ)⁻¹ * v), ?_, ?_⟩
    · simpa using hlt
    rw [ringTwistTube_eq _ _ (by simp; exact hlt.le)]
    refine congrArg ringGlue (Prod.ext (congrArg Circle.exp hs) (Subtype.ext ?_))
    show (Circle.exp (2 * Real.pi * (s / (2 * Real.pi))) : ℂ) *
      ((Circle.exp s : ℂ)⁻¹ * (v : ℂ)) = v
    rw [hs, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

theorem ringCoord_discTwist (q : Space) : ringCoord (discTwist q) = ringCoord q := by
  unfold discTwist
  split_ifs
  · obtain ⟨h1, h2⟩ := turnAxis_radius (2 * Real.arccos (-(12 * q 1))) q
    simp only [ringCoord, h1, h2]
  · rfl

theorem discTwist_mem_cube {q : Space} (hq : q ∈ standardCube) : discTwist q ∈ standardCube := by
  unfold discTwist
  split_ifs with h
  · obtain ⟨h1, h2⟩ := turnAxis_radius (2 * Real.arccos (-(12 * q 1))) q
    refine ⟨?_, h2 ▸ hq.2.1, ?_⟩ <;>
      exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
  · exact hq

theorem discTwist_injective : Function.Injective discTwist := by
  intro q q' e
  have h1 := congrArg (fun x => x 1) e
  have hr := congrArg (fun x => x 0 ^ 2 + x 2 ^ 2) e
  have k1 : ∀ x, discTwist x 1 = x 1 ∧ discTwist x 0 ^ 2 + discTwist x 2 ^ 2 = x 0 ^ 2 + x 2 ^ 2 :=
    fun x => by
      unfold discTwist
      split_ifs
      · exact ⟨(turnAxis_radius _ x).2, (turnAxis_radius _ x).1⟩
      · exact ⟨rfl, rfl⟩
  simp only [k1] at h1 hr
  unfold discTwist at e
  rw [h1, hr] at e
  split_ifs at e
  · rw [← turnAxis_neg (2 * Real.arccos (-(12 * q' 1))) q, e, turnAxis_neg]
  · exact e

theorem exists_discTwist_eq (q : Space) : ∃ q', discTwist q' = q := by
  by_cases h : q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 4
  · refine ⟨turnAxis (-(2 * Real.arccos (-(12 * q 1)))) q, ?_⟩
    obtain ⟨h1, h2⟩ := turnAxis_radius (-(2 * Real.arccos (-(12 * q 1)))) q
    rw [discTwist, if_pos (h1.trans_le h), h2]
    simpa using turnAxis_neg (-(2 * Real.arccos (-(12 * q 1)))) q
  · exact ⟨q, if_neg h⟩

/-- Outside the tube the twist is continuous. -/
theorem continuousOn_discTwist : ContinuousOn discTwist {q | 1 / 12 ≤ ‖ringCoord q‖} := by
  have hR : Continuous fun q : Space => q 0 ^ 2 + q 2 ^ 2 := by fun_prop
  refine ContinuousOn.if ?_ ?_ continuousOn_id
  · rintro q ⟨hq, hfr⟩
    have hr : q 0 ^ 2 + q 2 ^ 2 = 1 / 4 :=
      frontier_le_subset_eq hR continuous_const hfr
    have hy : 1 / 12 ≤ |q 1| := by
      have e : ringCoord q = ((-(q 1) : ℝ) : ℂ) := by
        rw [ringCoord, hr, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp
      rw [mem_ofPred_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_neg] at hq
      exact hq
    rcases le_abs.1 hy with h | h
    · rw [Real.arccos_of_le_neg_one (by linarith)]
      simp [turnAxis]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp
    · rw [Real.arccos_of_one_le (by linarith)]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [turnAxis]
  · refine Continuous.continuousOn ?_
    unfold turnAxis
    fun_prop

theorem circle_exp_arccos_re (v : Circle) :
    Circle.exp (Real.arccos (v : ℂ).re) = if 0 ≤ (v : ℂ).im then v else v⁻¹ := by
  have hu : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe v
    rw [Complex.normSq_apply] at this
    linarith
  have hre := abs_le.1 ((Complex.abs_re_le_norm (v : ℂ)).trans (Circle.norm_coe v).le)
  have hs : Real.sin (Real.arccos (v : ℂ).re) = |(v : ℂ).im| := by
    rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  by_cases h : 0 ≤ (v : ℂ).im
  · rw [if_pos h]
    refine Subtype.ext (Complex.ext ?_ ?_)
    · simp [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre.1 hre.2]
    · simp [Complex.exp_ofReal_mul_I_im, hs, abs_of_nonneg h]
  · rw [if_neg h]
    refine Subtype.ext (Complex.ext ?_ ?_)
    · simp [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre.1 hre.2]
    · simp [Complex.exp_ofReal_mul_I_im, hs, abs_of_nonpos (not_le.1 h).le]

/-- On the boundary of the tube the twist carries the parallels of framing one to meridians. -/
theorem discTwist_ringTwistTube (t θ : ℝ) :
    discTwist (ringTwistTube (t, (Circle.exp θ : ℂ))) = blowDownTorus (Circle.exp θ,
      ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
  rw [ringTwistTube_eq t _ (Circle.norm_coe _).le]
  set w := Circle.exp (2 * Real.pi * t)
  set z := Circle.exp θ
  have hv : ((w : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
  have hX : blowDownTorus (z, ⟨w, by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) =
      ringGlue (z⁻¹ * Circle.exp (Real.arccos ((w * z : Circle) : ℂ).re), ⟨(w : ℂ) * z, hv⟩) := by
    refine congrArg ringGlue (Prod.ext ?_ (Subtype.ext (mul_comm _ _)))
    show z⁻¹ * Circle.exp (Real.arccos ((z : ℂ) * (w : ℂ)).re) = _
    rw [Circle.coe_mul, mul_comm (z : ℂ)]
  rw [hX, circle_exp_arccos_re]
  set q := ringGlue (w, ⟨(w : ℂ) * z, hv⟩)
  have hc := ringCoord_ringGlue w ⟨(w : ℂ) * z, hv⟩
  have him : √(q 0 ^ 2 + q 2 ^ 2) - 1 / 2 = ((w : ℂ) * z).im / 12 := by
    simpa [ringCoord, q] using congrArg Complex.im hc
  have hre : -(12 * q 1) = ((w : ℂ) * z).re := by
    have e := congrArg Complex.re hc
    simp [ringCoord] at e
    simp only [q, Complex.mul_re]
    linarith
  have hiff : q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 4 ↔ ((w : ℂ) * z).im ≤ 0 := by
    have hs := Real.sq_sqrt (show 0 ≤ q 0 ^ 2 + q 2 ^ 2 by positivity)
    have h0 := Real.sqrt_nonneg (q 0 ^ 2 + q 2 ^ 2)
    constructor <;> intro h <;> nlinarith
  unfold discTwist
  by_cases h : q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 4
  · rw [if_pos h, hre, turnAxis_ringGlue]
    refine congrArg ringGlue (Prod.ext ?_ rfl)
    show Circle.exp (2 * Real.arccos ((w * z : Circle) : ℂ).re) * w = _
    rw [two_mul, Circle.exp_add, circle_exp_arccos_re]
    split_ifs with hp
    · have him0 : ((w * z : Circle) : ℂ).im = 0 := le_antisymm (hiff.1 h) hp
      have hsq : (w * z : Circle) * (w * z) = 1 := by
        refine Subtype.ext (Complex.ext ?_ ?_) <;> simp only [Circle.coe_mul, Circle.coe_one,
          Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at him0 ⊢
        · have := Circle.normSq_coe (w * z)
          rw [Complex.normSq_apply, Circle.coe_mul, Complex.mul_re, Complex.mul_im] at this
          rw [him0] at this ⊢
          linarith
        · rw [him0]; ring
      calc (w * z) * (w * z) * w = w := by rw [hsq, one_mul]
        _ = z⁻¹ * (w * z) := by rw [mul_comm w z, inv_mul_cancel_left]
    · simp [mul_left_comm, mul_assoc]
  · rw [if_neg h]
    refine congrArg ringGlue (Prod.ext ?_ rfl)
    show w = _
    have hp : 0 ≤ ((w * z : Circle) : ℂ).im := (not_le.1 fun h' => h (hiff.2 h')).le
    rw [if_pos hp, mul_comm w z, inv_mul_cancel_left]

theorem blowDownTorus_injective : Function.Injective blowDownTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (ringGlue_injective h)
  have h2' : (z : ℂ) * (w : ℂ) = (z' : ℂ) * (w' : ℂ) := congrArg Subtype.val h2
  rw [h2'] at h1
  obtain rfl : z = z' := inv_injective (mul_right_cancel h1)
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero z) h2'))

theorem continuous_blowDownTorus : Continuous blowDownTorus := by
  refine continuous_ringGlue.comp (Continuous.prodMk ?_ (Continuous.subtype_mk (by fun_prop) _))
  exact continuous_fst.inv.mul (Circle.exp.continuous.comp
    (Real.continuous_arccos.comp (by fun_prop)))

theorem ringCoord_blowDownTorus (p : Circle × closedBall (0 : ℂ) 1) :
    ‖ringCoord (blowDownTorus p)‖ = ‖(p.2 : ℂ)‖ / 12 := by
  rw [blowDownTorus, ringCoord_ringGlue, norm_div, norm_mul, Circle.norm_coe, one_mul,
    Complex.norm_ofNat]

/-- The torus fills the tube. -/
theorem exists_blowDownTorus {q : Space} (h : ‖ringCoord q‖ ≤ 1 / 12) :
    ∃ p, blowDownTorus p = q := by
  obtain ⟨⟨u, v⟩, rfl, -⟩ := exists_ringGlue h
  have hw : ((Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹ : Circle) : ℂ)⁻¹ * v ∈
      closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 v.2
  refine ⟨(Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹, ⟨_, hw⟩), ?_⟩
  have e : ((Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹ : Circle) : ℂ) *
      (((Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹ : Circle) : ℂ)⁻¹ * v) = v := by
    rw [← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  refine congrArg ringGlue (Prod.ext ?_ (Subtype.ext e))
  show (Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹)⁻¹ *
    Circle.exp (Real.arccos (((Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹ : Circle) : ℂ) *
      (((Circle.exp (Real.arccos (v : ℂ).re) * u⁻¹ : Circle) : ℂ)⁻¹ * v)).re) = u
  rw [e, mul_inv_rev, inv_inv, inv_mul_cancel_right]

theorem contDiff_ringTwistTube : ContDiff ℝ ∞ ringTwistTube := by
  refine contDiff_ringTube.comp (contDiff_fst.prodMk ?_)
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
    contDiff_const).cexp.mul contDiff_snd

theorem fderiv_ringTwistTube (t : ℝ) :
    fderiv ℝ ringTwistTube (t, 0) (0, 1) =
      (1 / 12 : ℝ) • !₂[Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t),
        -Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)] := by
  set d : Space := (1 / 12 : ℝ) • !₂[Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t),
    -Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)]
  rw [← (contDiff_ringTwistTube.differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv]
  have e : (fun s : ℝ => ringTwistTube ((t, 0) + s • (0, (1 : ℂ)))) =
      fun s => ringTwistTube (t, 0) + s • d := by
    funext s
    have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
      simp [Complex.exp_ofReal_mul_I_im]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [ringTwistTube, ringTube, d, hre, him, -Circle.coe_exp] <;> ring
  rw [e]
  exact ((hasDerivAt_id' (0 : ℝ)).smul_const d |>.const_add _).deriv.trans (one_smul ℝ d)

theorem ringTwistTube_core (t : ℝ) : ringTwistTube (t, 0) = ringCore t := by
  rw [ringTwistTube, mul_zero, ringTube_core]

theorem ringTwistTube_injOn : InjOn ringTwistTube {p | p.1 ∈ Ico (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2} := by
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  have hn : ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ 2 → ‖(Circle.exp (2 * Real.pi * s) : ℂ) * v‖ ≤ 2 :=
    fun s v hv => by rw [norm_mul, Circle.norm_coe, one_mul]; exact hv
  obtain ⟨rfl, e⟩ := Prod.mk.inj (ringTube_injOn
    (x₁ := (t, (Circle.exp (2 * Real.pi * t) : ℂ) * w))
    (x₂ := (t', (Circle.exp (2 * Real.pi * t') : ℂ) * w'))
    ⟨ht, hn t w hw⟩ ⟨ht', hn t' w' hw'⟩ h)
  exact Prod.ext rfl (mul_left_cancel₀ (Circle.coe_ne_zero _) e)

end FiniteTypeFoundations

end
