/-
Values at a zero as means.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalFunction
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Values at a zero as means

Solutions near the normal zero at `1 / 2` are holomorphic, up to a factor.  So their values there
are means.  For products with the normal zero the weights are derivatives, and the means vanish.

## Main definitions

* `FloerAnalysis.Orientation.zeroVector`: the weight.
* `FloerAnalysis.Orientation.zeroTest`: the function of which it is a derivative.

## Main results

* `FloerAnalysis.Orientation.integral_zeroWeight_mul`: **the value as a mean.**
* `FloerAnalysis.Orientation.smul_zeroTest_sub`: **the weight of products with the normal zero.**
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory Metric
open StableMappingClass.Moduli (wirtinger wirtingerBar wirtinger_mul wirtinger_conj
  wirtinger_const_mul wirtinger_of_differentiableAt integral_wirtingerBar_mul_of_punctured
  contDiff_wirtinger)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} [NeZero d]

/-- Solutions near the zero times this function are holomorphic. -/
def growthFactor (a : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (a * z.im) * (1 + Real.exp (2 * Real.pi * z.im)) : ℝ)

theorem contDiff_growthFactor (a : ℝ) : ContDiff ℝ ∞ (growthFactor a) := by
  have h : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact Complex.ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp (contDiff_const.mul h)).mul
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul h))))

theorem wirtingerBar_growthFactor (a : ℝ) {z : ℂ} (h : |z.im| ≤ 1) :
    wirtingerBar (growthFactor a) z =
      Complex.I / 2 * (a + 2 * Real.pi * rise z.im) * growthFactor a z := by
  have h0 : (1 + Real.exp (2 * Real.pi * z.im)) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (a * t) * (1 + Real.exp (2 * Real.pi * t)))
      ((a + 2 * Real.pi * rise z.im) * (Real.exp (a * z.im) * (1 + Real.exp (2 * Real.pi * z.im))))
      z.im := by
    refine (((hasDerivAt_id z.im).const_mul a).exp.mul
      (((hasDerivAt_id z.im).const_mul (2 * Real.pi)).exp.const_add 1)).congr_deriv ?_
    rw [rise_of_abs_le h, logistic]
    simp only [id]
    field_simp
  have h2 : HasFDerivAt (growthFactor a) (Complex.ofRealCLM ∘L
      (ContinuousLinearMap.toSpanSingleton ℝ ((a + 2 * Real.pi * rise z.im) *
        (Real.exp (a * z.im) * (1 + Real.exp (2 * Real.pi * z.im))))) ∘L Complex.imCLM) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (h1.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  rw [wirtingerBar, h2.fderiv, growthFactor]
  simp
  ring

/-- A cut-off function about the zero. -/
def zeroCut : ContDiffBump (1 / 2 : ℂ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- The derivative of the cut-off function, divided by the coordinate. -/
def zeroWeight (z : ℂ) : ℂ := wirtingerBar (fun z => (zeroCut z : ℂ)) z * (z - 1 / 2)⁻¹

private theorem contDiff_zeroCut : ContDiff ℝ ∞ fun z => (zeroCut z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp zeroCut.contDiff

private theorem tsupport_zeroCut :
    tsupport (fun z => (zeroCut z : ℂ)) ⊆ closedBall (1 / 2) (1 / 8) :=
  closure_minimal (fun z hz => not_lt.1 fun h => hz (by
    change (zeroCut z : ℂ) = 0
    rw [zeroCut.zero_of_le_dist (le_of_lt h), Complex.ofReal_zero])) isClosed_closedBall

private theorem zeroCut_eventuallyEq {z : ℂ} (hz : z ∈ ball (1 / 2 : ℂ) (1 / 16)) :
    (fun z => (zeroCut z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [zeroCut.eventuallyEq_one_of_mem_ball hz] with w hw
  rw [hw, Pi.one_apply, Complex.ofReal_one]

theorem zeroWeight_eq_zero {z : ℂ} (hz : z ∉ closedBall (1 / 2 : ℂ) (1 / 8)) :
    zeroWeight z = 0 := by
  have h1 : (fun z => (zeroCut z : ℂ)) =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hz (tsupport_zeroCut h)
  rw [zeroWeight, wirtingerBar, h1.fderiv_eq]
  simp

theorem continuous_zeroWeight : Continuous zeroWeight := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 1 / 2
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (1 / 2 : ℂ) (1 / 16) by simp [hz])]
      with w hw
    rw [zeroWeight, wirtingerBar, (zeroCut_eventuallyEq hw).fderiv_eq]
    simp
  · exact (contDiff_wirtinger contDiff_zeroCut).2.continuous.continuousAt.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz))

/-- The weights are integrable. -/
theorem integrable_zeroWeight_mul {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (1 / 2 : ℂ) (1 / 4), DifferentiableAt ℂ F z) :
    Integrable fun z => zeroWeight z * F z := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
    (.intro (isCompact_closedBall (1 / 2 : ℂ) (1 / 8)) fun z hz => by
      rw [zeroWeight_eq_zero hz, zero_mul])
  by_cases hz : z ∈ ball (1 / 2 : ℂ) (1 / 4)
  · exact continuous_zeroWeight.continuousAt.mul (hF z hz).continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (show z ∈ (closedBall (1 / 2 : ℂ)
      (1 / 8))ᶜ from fun h => hz (closedBall_subset_ball (by norm_num) h))] with w hw
    rw [zeroWeight_eq_zero hw, zero_mul]

/-- **The value at the zero** of a solution near it is a mean. -/
theorem integral_zeroWeight_mul {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (1 / 2 : ℂ) (1 / 4), DifferentiableAt ℂ F z) :
    ∫ z, zeroWeight z * F z = -(Real.pi * F (1 / 2)) := by
  have h1 := integral_wirtingerBar_mul_of_punctured (χ := fun z => (zeroCut z : ℂ)) (c := 1 / 2)
    (r := 1 / 32) (R := 1 / 4) (g := fun z => (z - 1 / 2)⁻¹ • F z) (by norm_num)
    (contDiff_zeroCut.of_le (by simp))
    (tsupport_zeroCut.trans (closedBall_subset_ball (by norm_num)))
    (fun z hz => zeroCut_eventuallyEq (closedBall_subset_ball (by norm_num) hz))
    fun z hz => DifferentiableAt.differentiableWithinAt (.fun_smul
      (.fun_inv (differentiableAt_id.sub_const (1 / 2 : ℂ)) (sub_ne_zero.2 hz.2)) (hF z hz.1))
  rw [DiffContOnCl.circleIntegral_sub_inv_smul (R := 1 / 32) (c := 1 / 2) (w := 1 / 2) (f := F)
    ⟨fun z hz => (hF z (ball_subset_ball (by norm_num) hz)).differentiableWithinAt, fun z hz =>
      (hF z (closedBall_subset_ball (by norm_num) (closure_ball_subset_closedBall
        hz))).continuousAt.continuousWithinAt⟩ (by simp)] at h1
  have h2 : ∫ z, zeroWeight z * F z =
      ∫ z, wirtingerBar (fun z => (zeroCut z : ℂ)) z * (z - 1 / 2)⁻¹ • F z := by
    simp only [zeroWeight, smul_eq_mul, mul_assoc]
  rw [h2]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (h1.trans ?_)
  rw [smul_eq_mul]
  ring

/-- The weight of the equations at the zero. -/
def zeroVector (d : ℕ) [NeZero d] (a : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
  (conj (zeroWeight z) * growthFactor a z) • EuclideanSpace.single 0 1

theorem continuous_zeroVector (a : ℝ) : Continuous (zeroVector d a) :=
  ((Complex.continuous_conj.comp continuous_zeroWeight).mul
    (contDiff_growthFactor a).continuous).smul continuous_const

theorem hasCompactSupport_zeroVector (a : ℝ) : HasCompactSupport (zeroVector d a) :=
  .intro (isCompact_closedBall (1 / 2 : ℂ) (1 / 8)) fun z hz => by
    rw [zeroVector, zeroWeight_eq_zero hz, map_zero, zero_mul, zero_smul]

/-- The normal zero near it, divided by the coordinate. -/
def zeroQuotient : ℂ → ℂ := dslope (fun w => 1 - Complex.exp (-(2 * Real.pi * Complex.I) * w)) 0

theorem differentiable_zeroQuotient : Differentiable ℂ zeroQuotient := by
  rw [← differentiableOn_univ, zeroQuotient, Complex.differentiableOn_dslope univ_mem]
  fun_prop

theorem angleExp_half : angleExp (1 / 2) = -1 := by
  rw [angleExp, ← Complex.exp_pi_mul_I]
  push_cast
  ring_nf

/-- The normal zero near it. -/
theorem zeroFunction_half {z : ℂ} (h : |z.im| ≤ 1) : zeroFunction (1 / 2, 0) (z.re, z.im) =
    (z - 1 / 2) * zeroQuotient (z - 1 / 2) / (1 + Real.exp (2 * Real.pi * z.im) : ℝ) := by
  have h1 : (z - 1 / 2) * zeroQuotient (z - 1 / 2) =
      1 - Complex.exp (-(2 * Real.pi * Complex.I) * (z - 1 / 2)) := by
    have h2 := sub_smul_dslope (fun w => 1 - Complex.exp (-(2 * Real.pi * Complex.I) * w)) 0
      (z - 1 / 2)
    simpa [zeroQuotient] using h2
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I) * (z - 1 / 2)) =
      -(Real.exp (2 * Real.pi * z.im) * angleExp (-z.re)) := by
    have h3 : -(2 * Real.pi * Complex.I) * (z - 1 / 2) =
        (2 * Real.pi * z.im : ℝ) + (2 * Real.pi * -z.re : ℝ) * Complex.I + Real.pi * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z]
      push_cast
      linear_combination -(2 * Real.pi * z.im : ℂ) * Complex.I_mul_I
    rw [h3, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, angleExp, Complex.ofReal_exp]
    ring
  have h5 : (1 + Real.exp (2 * Real.pi * z.im) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + Real.exp (2 * Real.pi * z.im) by positivity).ne'
  rw [h1, h2, zeroFunction, zeroNum, zeroDen]
  simp only [sub_zero]
  rw [angleExp_sub, angleExp_half, rise_of_abs_le h, logistic]
  generalize Real.exp (2 * Real.pi * z.im) = e at h5
  push_cast
  have h6 : 1 - (e : ℂ) / (1 + e) - e / (1 + e) * -1 = 1 := by ring
  rw [h6, div_one]
  field_simp
  ring

private def testFactor (a : ℝ) (z : ℂ) : ℂ :=
  Complex.I / 2 * (Real.exp (a * z.im) : ℝ) * conj (zeroCut z * zeroQuotient (z - 1 / 2))

private theorem contDiff_zeroQuotient : ContDiff ℝ ∞ fun z : ℂ => zeroQuotient (z - 1 / 2) :=
  (differentiable_zeroQuotient.contDiff.restrict_scalars ℝ).comp (contDiff_id.sub contDiff_const)

private theorem contDiff_exp_im (a : ℝ) :
    ContDiff ℝ ∞ fun z : ℂ => ((Real.exp (a * z.im) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul Complex.imCLM.contDiff))

private theorem contDiff_testFactor (a : ℝ) : ContDiff ℝ ∞ (testFactor a) :=
  (contDiff_const.mul (contDiff_exp_im a)).mul
    (Complex.conjCLE.contDiff.comp (contDiff_zeroCut.mul contDiff_zeroQuotient))

private theorem wirtinger_testFactor (a : ℝ) (z : ℂ) :
    a * testFactor a z - 2 * Complex.I * wirtinger (testFactor a) z =
      (Real.exp (a * z.im) : ℝ) *
        conj (wirtingerBar (fun z => (zeroCut z : ℂ)) z * zeroQuotient (z - 1 / 2)) := by
  have h1 := (contDiff_exp_im a).differentiable (by simp) z
  have h2 := contDiff_zeroCut.differentiable (by simp) z
  have h3 := contDiff_zeroQuotient.differentiable (by simp) z
  have h4 : wirtinger (fun z : ℂ => ((Real.exp (a * z.im) : ℝ) : ℂ)) z =
      -(Complex.I * a / 2) * (Real.exp (a * z.im) : ℝ) := by
    have h5 : HasFDerivAt (fun z : ℂ => ((Real.exp (a * z.im) : ℝ) : ℂ)) (Complex.ofRealCLM ∘L
        ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (a * z.im) * a) ∘L Complex.imCLM) z := by
      have h6 := ((hasDerivAt_id z.im).const_mul a).exp
      rw [mul_one] at h6
      exact Complex.ofRealCLM.hasFDerivAt.comp z
        (h6.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
    rw [wirtinger, h5.fderiv]
    simp
    ring
  have h5 : wirtingerBar (fun z : ℂ => zeroQuotient (z - 1 / 2)) z = 0 :=
    (wirtinger_of_differentiableAt ((differentiable_zeroQuotient _).comp z
      (differentiableAt_id.sub_const _))).2
  have h6 := (wirtinger_mul (f := fun z : ℂ => Complex.I / 2 * ((Real.exp (a * z.im) : ℝ) : ℂ))
    (g := fun z => conj (zeroCut z * zeroQuotient (z - 1 / 2))) (h1.const_mul _)
    (Complex.conjCLE.differentiableAt.comp z (h2.fun_mul h3))).1
  have h7 : wirtinger (testFactor a) z = _ := h6
  rw [h7, (wirtinger_const_mul _ h1).1, h4, (wirtinger_conj (h2.fun_mul h3)).1,
    (wirtinger_mul h2 h3).2, h5, mul_zero, add_zero, testFactor]
  linear_combination (a * Complex.I / 2 * (Real.exp (a * z.im) : ℝ) *
    conj (zeroCut z * zeroQuotient (z - 1 / 2)) - (Real.exp (a * z.im) : ℝ) *
      conj (wirtingerBar (fun z => (zeroCut z : ℂ)) z * zeroQuotient (z - 1 / 2))) *
        Complex.I_mul_I

/-- A function of which the equations at the zero are derivatives. -/
def zeroTest (d : ℕ) [NeZero d] (a : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
  testFactor a z • EuclideanSpace.single 0 1

theorem exists_zeroTest_eq (a : ℝ) (z : ℂ) :
    ∃ c : ℂ, zeroTest d a z = c • EuclideanSpace.single 0 1 := ⟨_, rfl⟩

theorem contDiff_zeroTest (a : ℝ) : ContDiff ℝ ∞ (zeroTest d a) :=
  (contDiff_testFactor a).smul contDiff_const

theorem zeroTest_eq_zero (a : ℝ) {z : ℂ} (hz : z ∉ ball (1 / 2 : ℂ) (1 / 8)) :
    zeroTest d a z = 0 := by
  have h1 : zeroCut z = 0 := zeroCut.zero_of_le_dist (not_lt.1 hz)
  rw [zeroTest, testFactor, h1, Complex.ofReal_zero, zero_mul, map_zero, mul_zero, zero_smul]

/-- **The equations at the zero** are derivatives. -/
theorem smul_zeroTest_sub (a : ℝ) (z : ℂ) : a • zeroTest d a z -
      (fderiv ℝ (zeroTest d a) z Complex.I + Complex.I • fderiv ℝ (zeroTest d a) z 1) =
    conj (zeroFunction (1 / 2, 0) (z.re, z.im)) • zeroVector d a z := by
  have h1 (v : ℂ) : fderiv ℝ (zeroTest d a) z v =
      fderiv ℝ (testFactor a) z v • EuclideanSpace.single 0 1 := by
    have h2 := ((contDiff_testFactor a).differentiable (by simp) z).hasFDerivAt.smul_const
      (EuclideanSpace.single (0 : Fin d) (1 : ℂ))
    exact congrArg (· v) h2.fderiv
  have h2 : (fderiv ℝ (testFactor a) z Complex.I + Complex.I * fderiv ℝ (testFactor a) z 1) =
      2 * Complex.I * wirtinger (testFactor a) z := by
    rw [wirtinger]
    linear_combination fderiv ℝ (testFactor a) z Complex.I * Complex.I_mul_I
  have h3 : a • zeroTest d a z = (a * testFactor a z) • EuclideanSpace.single 0 1 := by
    rw [zeroTest, ← Complex.coe_smul, smul_smul]
  rw [h1, h1, smul_smul, ← add_smul, h2, h3, ← sub_smul, wirtinger_testFactor, zeroVector,
    smul_smul]
  refine congrArg (· • _) ?_
  set w := wirtingerBar (fun z => (zeroCut z : ℂ)) z with hw
  by_cases hz : z ∈ closedBall (1 / 2 : ℂ) (1 / 8)
  · have h4 : |z.im| ≤ 1 := by
      have h5 := (Complex.abs_im_le_norm (z - 1 / 2)).trans (mem_closedBall_iff_norm.1 hz)
      have h6 : |z.im| ≤ 1 / 8 := by simpa using h5
      linarith
    have h5 : w * zeroQuotient (z - 1 / 2) =
        (z - 1 / 2) * zeroQuotient (z - 1 / 2) * (w * (z - 1 / 2)⁻¹) := by
      by_cases h0 : z = 1 / 2
      · have h6 : w = 0 := by
          have h7 := wirtinger_of_differentiableAt (f := fun _ : ℂ => (1 : ℂ)) (z := z)
            (differentiableAt_const _)
          rw [hw, wirtingerBar, (zeroCut_eventuallyEq (by simp [h0])).fderiv_eq]
          exact h7.2
        rw [h6, zero_mul, zero_mul, mul_zero]
      · linear_combination (-w * zeroQuotient (z - 1 / 2)) * mul_inv_cancel₀ (sub_ne_zero.2 h0)
    have h6 : (1 + Real.exp (2 * Real.pi * z.im) : ℝ) ≠ 0 := by positivity
    rw [zeroFunction_half h4, zeroWeight, ← hw, h5, map_mul, map_div₀, Complex.conj_ofReal,
      growthFactor, Complex.ofReal_mul (Real.exp _)]
    generalize (1 + Real.exp (2 * Real.pi * z.im) : ℝ) = e at h6
    have h7 : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h6
    field_simp
  · have h4 : w = 0 := by
      have h5 : (fun z => (zeroCut z : ℂ)) =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hz (tsupport_zeroCut h)
      rw [hw, wirtingerBar, h5.fderiv_eq]
      simp
    rw [h4, zeroWeight_eq_zero hz, map_zero, zero_mul, zero_mul, map_zero, mul_zero, mul_zero]

end FloerAnalysis.Orientation
