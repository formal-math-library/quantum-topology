/-
A functional of two functions on the circle whose kernel jumps along the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.FieldTheory.BVBFV.PairDistribution
import Mathlib.MeasureTheory.Function.Floor

/-!
# The propagator of the circle as a kernel

The sawtooth of the difference of two angles inverts the derivative on functions of mean zero.  It
jumps along the diagonal and is smooth up to both sides of it, so it is a function on the
compactified configuration space of two points that does not come from a smooth function on the
square.  Its integral against two functions on the circle does not vanish.

## Main definitions

* `BVBFV.DiscModel.sawtooth`: the function of period one that is `s - 1 / 2` for `0 < s < 1`.
* `BVBFV.DiscModel.sawtoothFunctional V`: the functional of two functions on the circle with this
  kernel.

## Main results

* `BVBFV.DiscModel.integral_sawtooth_mul_deriv`: the sawtooth inverts the derivative.
* `BVBFV.DiscModel.sawtoothFunctional_sine_cosine`: the value on the sine and the cosine.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

namespace DiscModel

/-- The sawtooth of period one, which jumps at the integers. -/
def sawtooth (s : ℝ) : ℝ :=
  Int.fract s - 1 / 2

/-- The sawtooth is bounded. -/
theorem abs_sawtooth_le (s : ℝ) : |sawtooth s| ≤ 1 / 2 := by
  rw [sawtooth, abs_le]
  constructor <;> linarith [Int.fract_nonneg s, (Int.fract_lt_one s).le]

/-- The sawtooth is measurable. -/
theorem measurable_sawtooth : Measurable sawtooth :=
  measurable_fract.sub_const _

/-- Against a function of period one the sawtooth becomes a linear function. -/
theorem integral_sawtooth_sub_mul {G : ℝ → ℝ} (hG : Function.Periodic G 1) (t : ℝ) :
    ∫ t' in (0 : ℝ)..1, sawtooth (t' - t) * G t' =
      ∫ s in (0 : ℝ)..1, (s - 1 / 2) * G (s + t) := by
  have h1 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
    (fun s => sawtooth s * G (s + t)) t
  simp only [sub_add_cancel] at h1
  have hp : Function.Periodic (fun s => sawtooth s * G (s + t)) 1 := fun s => by
    simp only [sawtooth, Int.fract_add_one]
    rw [add_right_comm, hG]
  have h2 := hp.intervalIntegral_add_eq (0 - t) 0
  rw [h1, show (1 : ℝ) - t = 0 - t + 1 by ring, h2, zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs hs'
  rw [uIoc_of_le zero_le_one] at hs'
  rw [sawtooth, Int.fract_eq_self.2 ⟨hs'.1.le, lt_of_le_of_ne hs'.2 hs⟩]

/-- **The sawtooth inverts the derivative** on functions of period one and mean zero. -/
theorem integral_sawtooth_mul_deriv {H H' : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (H' t) t)
    (hH' : Continuous H') (hp : Function.Periodic H 1) (h0 : ∫ s in (0 : ℝ)..1, H s = 0) (t : ℝ) :
    ∫ t' in (0 : ℝ)..1, sawtooth (t' - t) * H' t' = H t := by
  have hp' : Function.Periodic H' 1 := fun s =>
    ((hH (s + 1)).comp_add_const s 1).unique (by simpa only [hp _] using hH s)
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun s => (hH s).continuousAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun s => s - 1 / 2) (u' := fun _ => 1) (v := fun s => H (s + t))
    (v' := fun s => H' (s + t))
    (fun s _ => (hasDerivAt_id s).sub_const _) (fun s _ => (hH (s + t)).comp_add_const s t)
    (continuous_const.intervalIntegrable _ _)
    ((hH'.comp (continuous_add_const t)).intervalIntegrable _ _)
  have h2 : ∫ s in (0 : ℝ)..1, H (s + t) = 0 := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 t,
      hp.intervalIntegral_add_eq t 0, zero_add, h0]
  rw [integral_sawtooth_sub_mul hp' t, h1]
  simp only [one_mul, h2, zero_add, add_comm 1 t, hp t]
  ring

/-- A smooth function on the circle as a field. -/
def circleField (s : Circle → ℝ) (hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ s) : formsOn disc disc.aPart 0 :=
  ⟨fun x : disc.N => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0) (s x),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hs, fun y hy => absurd (Set.mem_univ y) hy⟩

/-- Two angles as a pair of points of the circle. -/
def anglePair : C(ℝ × ℝ, disc.N × disc.N) :=
  ⟨fun x => (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)),
    (Circle.exp.continuous.comp (by fun_prop)).prodMk (Circle.exp.continuous.comp (by fun_prop))⟩

/-- The sawtooth of the difference of two angles is integrable. -/
theorem integrable_sawtooth : Integrable (fun x : ℝ × ℝ => sawtooth (x.2 - x.1))
    (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
  Measure.integrableOn_of_bounded
    ((Metric.isBounded_Ioc 0 1).prod (Metric.isBounded_Ioc 0 1)).measure_lt_top.ne
    (measurable_sawtooth.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    (.of_forall fun _ => abs_sawtooth_le _)

/-- The functional of two functions on the circle whose kernel is the sawtooth of the difference of
the angles. -/
def sawtoothMeasure : C(disc.N × disc.N, ℝ) →L[ℝ] ℂ :=
  densityMeasure (P := disc) integrable_sawtooth anglePair

/-- Its value on a product is an iterated integral over the angles. -/
theorem measurePairing_sawtoothMeasure (a b : formsOn disc disc.aPart 0) :
    measurePairing sawtoothMeasure a b = ((∫ t in (0 : ℝ)..1,
      fieldFunction a (Circle.exp (2 * Real.pi * t)) * ∫ t' in (0 : ℝ)..1,
        sawtooth (t' - t) * fieldFunction b (Circle.exp (2 * Real.pi * t')) : ℝ) : ℂ) := by
  refine congrArg ((↑) : ℝ → ℂ) ((setIntegral_prod _ (integrable_mul_continuousMap
    integrable_sawtooth anglePair _)).trans ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t' => ?_)
  exact mul_left_comm _ _ _

/-- The sine of the angle as a field. -/
def sineField : formsOn disc disc.aPart 0 :=
  circleField (fun x => (x : ℂ).im) (Complex.imCLM.contMDiff.comp contMDiff_coe_circle)

/-- The cosine of the angle as a field. -/
def cosineField : formsOn disc disc.aPart 0 :=
  circleField (fun x => (x : ℂ).re) (Complex.reCLM.contMDiff.comp contMDiff_coe_circle)

/-- The sine field at an angle. -/
theorem fieldFunction_sineField (t : ℝ) : fieldFunction sineField (Circle.exp t) = Real.sin t := by
  show (Circle.exp t : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The cosine field at an angle. -/
theorem fieldFunction_cosineField (t : ℝ) :
    fieldFunction cosineField (Circle.exp t) = Real.cos t := by
  show (Circle.exp t : ℂ).re = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- **The functional of the sawtooth is not zero.** -/
theorem sawtoothPairing_sub :
    measurePairing sawtoothMeasure sineField cosineField -
      measurePairing sawtoothMeasure cosineField sineField = ((2 * Real.pi)⁻¹ : ℝ) := by
  have hl (t : ℝ) : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc (t : ℝ) : ∫ t' in (0 : ℝ)..1, sawtooth (t' - t) * Real.cos (2 * Real.pi * t') =
      Real.sin (2 * Real.pi * t) / (2 * Real.pi) := by
    refine integral_sawtooth_mul_deriv (H := fun t => Real.sin (2 * Real.pi * t) / (2 * Real.pi))
      (fun t => ?_) (by fun_prop) (fun t => ?_) ?_ t
    · exact ((hl t).sin.div_const (2 * Real.pi)).congr_deriv
        (mul_div_cancel_right₀ _ Real.two_pi_pos.ne')
    · simp only [mul_add, mul_one, Real.sin_add_two_pi]
    · simp [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) Real.two_pi_pos.ne']
  have hs (t : ℝ) : ∫ t' in (0 : ℝ)..1, sawtooth (t' - t) * Real.sin (2 * Real.pi * t') =
      -Real.cos (2 * Real.pi * t) / (2 * Real.pi) := by
    refine integral_sawtooth_mul_deriv (H := fun t => -Real.cos (2 * Real.pi * t) / (2 * Real.pi))
      (fun t => ?_) (by fun_prop) (fun t => ?_) ?_ t
    · exact ((hl t).cos.neg.div_const (2 * Real.pi)).congr_deriv
        (by rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ Real.two_pi_pos.ne'])
    · simp only [mul_add, mul_one, Real.cos_add_two_pi]
    · simp [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) Real.two_pi_pos.ne']
  rw [measurePairing_sawtoothMeasure, measurePairing_sawtoothMeasure, ← Complex.ofReal_sub]
  simp only [fieldFunction_sineField, fieldFunction_cosineField, hc, hs]
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine congrArg ((↑) : ℝ → ℂ) (Eq.trans (intervalIntegral.integral_congr
    (g := fun _ => (2 * Real.pi)⁻¹) fun t _ => ?_) (by simp))
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp only
  field_simp
  linarith

/-- The functional of two functions on the circle whose kernel is the sawtooth of the difference of
their angles. -/
def sawtoothFunctional (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields disc)).Point → ℂ :=
  pairFunctional (W := (GradedSpace.ofDegrees V).prod (boundaryFields disc))
    (i := Sum.inr (Sum.inl 0)) (j := Sum.inr (Sum.inl 0)) (measurePairing sawtoothMeasure)

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The value of the functional on the sine and the cosine. -/
theorem sawtoothFunctional_sine_cosine :
    sawtoothFunctional V [⟨Sum.inr (Sum.inl 0), sineField⟩, ⟨Sum.inr (Sum.inl 0), cosineField⟩] =
      ((2 * Real.pi)⁻¹ : ℝ) := by
  let W := (GradedSpace.ofDegrees V).prod (boundaryFields disc)
  let B := measurePairing sawtoothMeasure
  have hk : koszulSign ℂ (1 : ℤ) 1 = -1 := by simp [koszulSign]
  have e (a : formsOn disc disc.aPart 0) :
      W.component (Sum.inr (Sum.inl 0)) ⟨Sum.inr (Sum.inl 0), a⟩ = a :=
    W.component_self _ _
  refine Eq.trans ?_ sawtoothPairing_sub
  rw [sub_eq_add_neg, ← neg_one_mul, ← hk]
  exact congrArg₂ (fun x y => x + koszulSign ℂ (1 : ℤ) 1 * y)
    (congrArg₂ (fun a b => B a b) (e _) (e _)) (congrArg₂ (fun a b => B a b) (e _) (e _))

end DiscModel

end BVBFV

end
