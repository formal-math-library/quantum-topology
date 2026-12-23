/-
Homeomorphisms of the plane that move points along the circles about the origin.
-/
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Shifts of the angle

A shift of the angle from the top by a periodic amount, scaled by a share that depends on the
radius, is a homeomorphism of the plane when each shifted angle increases with the angle.

## Main definitions

* `Canon.CraneYetter.topAngle`: the angle from the top, clockwise;
* `Canon.CraneYetter.angleShift`: the shift.

## Main results

* `Canon.CraneYetter.angleShift_eq`: the shift at a representative of the angle;
* `Canon.CraneYetter.bijective_angleShift`, `continuous_angleShift`: it is a homeomorphism, also
  with a parameter.
-/

open Set Function Real

noncomputable section

namespace Canon.CraneYetter

/-- The angle of a point from the top, clockwise. -/
def topAngle (w : ℂ) : ℝ :=
  -(w * -Complex.I).arg

/-- The shift of the angle by `g`, with the share `χ` of the radius. -/
def angleShift (g χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp ((-(χ ‖w‖ * g (topAngle w)) : ℝ) * Complex.I)

theorem norm_angleShift (g χ : ℝ → ℝ) (w : ℂ) : ‖angleShift g χ w‖ = ‖w‖ := by
  rw [angleShift, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A point is at its radius and angle. -/
theorem eq_topAngle (w : ℂ) :
    w = Complex.I * ((‖w‖ : ℂ) * Complex.exp ((-topAngle w : ℝ) * Complex.I)) := by
  have h := Complex.norm_mul_exp_arg_mul_I (w * -Complex.I)
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one] at h
  rw [topAngle, neg_neg, h]
  ring_nf
  simp

theorem exists_topAngle_eq (φ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, topAngle (Complex.I * ((r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I))) =
      φ + k * (2 * π) := by
  have e : Complex.I * ((r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I)) * -Complex.I =
      (r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    ring_nf
    simp
  rw [topAngle, e, Complex.arg_real_mul _ hr, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((((Real.cos (-φ) : ℝ) : ℂ) + ((Real.sin (-φ) : ℝ) : ℂ) * Complex.I).arg : Real.Angle) =
      ((-φ : ℝ) : Real.Angle) by
      simpa using Complex.arg_cos_add_sin_mul_I_coe_angle ((-φ : ℝ) : Real.Angle))
  exact ⟨-k, by rw [Int.cast_neg]; linarith⟩

variable {g χ : ℝ → ℝ}

/-- The shift at any representative of the angle. -/
theorem angleShift_eq (hper : Periodic g (2 * π)) {φ r : ℝ} (hr : 0 < r) :
    angleShift g χ (Complex.I * ((r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I))) =
      Complex.I * ((r : ℂ) * Complex.exp ((-(φ + χ r * g φ) : ℝ) * Complex.I)) := by
  set w := Complex.I * ((r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I)) with hw
  have hn : ‖w‖ = r := by
    rw [hw, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, one_mul, mul_one]
  obtain ⟨k, hk⟩ := exists_topAngle_eq φ hr
  rw [← hw] at hk
  rw [angleShift, hn, hk, hper.int_mul k, hw, mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Where the amount is constant the shift is a rotation. -/
theorem angleShift_rigid (hper : Periodic g (2 * π)) {w : ℂ} {φ δ : ℝ}
    (hφ : ∃ k : ℤ, topAngle w = φ + k * (2 * π)) (hg : g φ = δ) :
    angleShift g χ w = w * Complex.exp ((-(χ ‖w‖ * δ) : ℝ) * Complex.I) := by
  obtain ⟨k, hk⟩ := hφ
  rw [angleShift, hk, hper.int_mul k, hg]

theorem bijective_angleShift (hper : Periodic g (2 * π))
    (hmono : ∀ r, StrictMono fun φ => φ + χ r * g φ) (hg : Continuous g) :
    Bijective (angleShift g χ) := by
  refine ⟨fun w w' e => ?_, fun v => ?_⟩
  · have hn : ‖w‖ = ‖w'‖ := by rw [← norm_angleShift g χ w, e, norm_angleShift]
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [norm_eq_zero.1 h0.symm, norm_eq_zero.1 (hn.symm.trans h0.symm)]
    have e1 := eq_topAngle w
    have e2 := eq_topAngle w'
    rw [← hn] at e2
    rw [e1, e2, angleShift_eq hper h0, angleShift_eq hper h0] at e
    have e3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne')
      (mul_left_cancel₀ Complex.I_ne_zero e)
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
    have hi := congrArg Complex.im hn'
    simp at hi
    have hshift : topAngle w' = topAngle w + n * (2 * π) := by
      refine (hmono ‖w‖).injective ?_
      show _ + χ ‖w‖ * g _ = _ + χ ‖w‖ * g _
      rw [hper.int_mul n]
      linarith
    rw [e1, e2, hshift]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  · rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · exact ⟨v, by rw [norm_eq_zero.1 h0.symm]; simp [angleShift]⟩
    have hb : ∃ C, ∀ φ, |χ ‖v‖ * g φ| ≤ C := by
      obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous (by positivity) hg).exists_norm_le
      exact ⟨|χ ‖v‖| * C, fun φ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self φ)) (abs_nonneg _)⟩
    obtain ⟨C, hC⟩ := hb
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc
      (show topAngle v - C ≤ topAngle v + C by linarith)
      (by fun_prop : ContinuousOn (fun φ => φ + χ ‖v‖ * g φ) _)
      (show topAngle v ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hC (topAngle v - C))).2],
        by linarith [(abs_le.1 (hC (topAngle v + C))).1]⟩)
    refine ⟨Complex.I * ((‖v‖ : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I)), ?_⟩
    rw [angleShift_eq hper h0, show φ + χ ‖v‖ * g φ = topAngle v from hφ]
    exact (eq_topAngle v).symm

/-- The shift is continuous, also with a parameter in the share. -/
theorem continuous_angleShift {T : Type*} [TopologicalSpace T] (hper : Periodic g (2 * π))
    (hg : Continuous g) {χ : T → ℝ → ℝ} (hχ : Continuous fun q : T × ℝ => χ q.1 q.2) :
    Continuous fun q : T × ℂ => angleShift g (χ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [show angleShift g (χ t) 0 = 0 by simp [angleShift], sub_zero, norm_angleShift]
    exact (continuous_norm.comp continuous_snd).tendsto' _ _ (by simp)
  set G : Real.Angle → ℝ := hper.lift with hG
  have hGc : Continuous G := hg.quotient_liftOn' _
  have e : (fun q : T × ℂ => angleShift g (χ q.1) q.2) = fun q => q.2 * Complex.exp
      ((-(χ q.1 ‖q.2‖ * G (-((q.2 * -Complex.I).arg : Real.Angle))) : ℝ) * Complex.I) := by
    funext q
    rw [angleShift, topAngle, ← Real.Angle.coe_neg, hG]
    rfl
  rw [e]
  have harg : ContinuousAt (fun q : T × ℂ => ((q.2 * -Complex.I).arg : Real.Angle)) (t, w) := by
    show ContinuousAt (((↑) ∘ Complex.arg : ℂ → Real.Angle) ∘
      fun q : T × ℂ => q.2 * -Complex.I) (t, w)
    exact ContinuousAt.comp (f := fun q : T × ℂ => q.2 * -Complex.I) (x := (t, w))
      (Complex.continuousAt_arg_coe_angle (mul_ne_zero hw (neg_ne_zero.2 Complex.I_ne_zero)))
      (by fun_prop)
  have hs : ContinuousAt (fun q : T × ℂ =>
      -(χ q.1 ‖q.2‖ * G (-((q.2 * -Complex.I).arg : Real.Angle)))) (t, w) :=
    ((hχ.comp (continuous_fst.prodMk (continuous_norm.comp continuous_snd))).continuousAt.mul
      (hGc.continuousAt.comp harg.neg)).neg
  exact continuousAt_snd.mul (Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp hs).mul continuousAt_const))

/-- The shift as a homeomorphism. -/
theorem exists_homeomorph_angleShift (hper : Periodic g (2 * π))
    (hmono : ∀ r, StrictMono fun φ => φ + χ r * g φ) (hg : Continuous g) (hχ : Continuous χ) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ w, Φ w = angleShift g χ w := by
  have hb := bijective_angleShift hper hmono hg
  have hc : Continuous (angleShift g χ) :=
    (continuous_angleShift (T := Unit) (χ := fun _ => χ) hper hg
      (hχ.comp continuous_snd)).comp ((continuous_const (y := ())).prodMk continuous_id)
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen hc fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hc.continuousOn hb.1.injOn, fun _ => rfl⟩

end Canon.CraneYetter

end
