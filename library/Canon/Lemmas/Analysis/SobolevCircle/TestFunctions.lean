/-
Smooth functions on the circle and their Sobolev norms.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Calculus
import Canon.Lemmas.Analysis.SobolevCircle.Smooth

/-!
# Smooth functions on the circle

The topology of the smooth functions on the circle is given by the bounds of the derivatives, or by
the Sobolev norms.

## Main definitions

* `SobolevCircle.testFunctions`: the smooth functions on the circle.

## Main results

* `SobolevCircle.exists_iteratedDeriv_le`, `SobolevCircle.exists_normSq_le`: the comparison.
-/

open Filter Function Topology Module MeasureTheory AddCircle
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SobolevCircle

open Space

variable (T : ℝ) {s : ℝ}

/-- The smooth functions on the circle of length `T`. -/
def testFunctions : Submodule ℝ C(AddCircle T, ℝ) where
  carrier := {f | ContDiff ℝ ∞ fun y : ℝ => f y}
  add_mem' {f g} hf hg := ContDiff.add (show ContDiff ℝ ∞ fun y : ℝ => f y from hf)
    (show ContDiff ℝ ∞ fun y : ℝ => g y from hg)
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  smul_mem' c f hf := ContDiff.const_smul c (show ContDiff ℝ ∞ fun y : ℝ => f y from hf)

variable {T}

/-- A smooth function on the circle is smooth on the line. -/
theorem contDiff_test (f : testFunctions T) : ContDiff ℝ ∞ fun y : ℝ => f.1 y := f.2

/-- The derivative of a smooth function on the circle. -/
theorem exists_hasDerivAt (f : testFunctions T) : ∃ f' : testFunctions T,
    ∀ y : ℝ, HasDerivAt (fun z : ℝ => f.1 z) (f'.1 y) y := by
  set g := fun y : ℝ => f.1 (y : AddCircle T) with hg
  have hper : Function.Periodic (deriv g) T := fun y => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · y) (funext fun z => by simp [g])
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_test f).deriv' (n := ∞)
  exact ⟨⟨⟨hper.lift, Continuous.quotient_liftOn' hd.continuous _⟩, hd⟩,
    fun y => ((contDiff_test f).differentiable (by simp) y).hasDerivAt⟩

variable [hT : Fact (0 < T)]

/-- A smooth function on the circle, read as a complex one. -/
def complexTest (f : testFunctions T) : C(AddCircle T, ℂ) :=
  ⟨fun x => (f.1 x : ℂ), Complex.continuous_ofReal.comp (map_continuous f.1)⟩

/-- A smooth function is of every class. -/
theorem energy_test_ne_top (s : ℝ) (f : testFunctions T) :
    energy s (fun x => (f.1 x : ℂ)) ≠ ⊤ :=
  energy_ne_top_of_contDiff s (complexTest f) (Complex.ofRealCLM.contDiff.comp (contDiff_test f))

/-- The element of a smooth function. -/
def ofTest (hs : 1 / 2 < s) : testFunctions T →ₗ[ℝ] Space s where
  toFun f := ofFun f.1 (energy_test_ne_top s f)
  map_add' f g := toFun_injective (T := T) hs (by
    rw [map_add, toFun_ofFun, toFun_ofFun, toFun_ofFun]
    rfl)
  map_smul' c f := toFun_injective (T := T) hs (by
    rw [map_smul, toFun_ofFun, toFun_ofFun]
    rfl)

/-- The function of the element of a smooth function. -/
theorem toFun_ofTest (hs : 1 / 2 < s) (f : testFunctions T) : toFun hs (ofTest hs f) = f.1 :=
  toFun_ofFun hs f.1 (energy_test_ne_top s f)

/-- The norm of the element of a smooth function. -/
theorem enorm_ofTest_sq (hs : 1 / 2 < s) (f : testFunctions T) :
    ‖ofTest hs f‖ₑ ^ 2 = energy s (complexTest f) := by
  rw [← energy_toFun (T := T) hs, toFun_ofTest]
  rfl

/-- The square of the Sobolev norm of a smooth function. -/
def normSq (s : ℝ) (f : testFunctions T) : ℝ := (energy s (complexTest f)).toReal

/-- Squares are not negative. -/
theorem normSq_nonneg (s : ℝ) (f : testFunctions T) : 0 ≤ normSq s f := ENNReal.toReal_nonneg

/-- The norm of the element of a smooth function. -/
theorem norm_ofTest_sq (hs : 1 / 2 < s) (f : testFunctions T) :
    ‖ofTest hs f‖ ^ 2 = normSq s f := by
  rw [normSq, ← enorm_ofTest_sq hs]
  simp

/-- The Sobolev norm of one order more, by the derivative. -/
theorem normSq_eq {f f' : testFunctions T}
    (h : ∀ y : ℝ, HasDerivAt (fun z : ℝ => f.1 z) (f'.1 y) y) (s : ℝ) :
    normSq (s + 1) f = normSq s f + (T / (2 * Real.pi)) ^ 2 * normSq s f' := by
  have h1 := energy_eq_add_energy_deriv (s + 1) (complexTest f) (complexTest f')
    fun y => (h y).ofReal_comp
  rw [add_sub_cancel_right] at h1
  have h2 : ∀ f : testFunctions T, energy s (complexTest f) ≠ ⊤ := energy_test_ne_top s
  rw [normSq, h1, ENNReal.toReal_add (h2 f) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h2 f')),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- The derivatives of a smooth function are controlled by its Sobolev norms. -/
theorem exists_iteratedDeriv_le (T : ℝ) [hT : Fact (0 < T)] (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : testFunctions T) (y : ℝ),
      iteratedDeriv j (fun z : ℝ => f.1 z) y ^ 2 ≤ C * normSq (j + 1) f := by
  induction j with
  | zero =>
    refine ⟨(∑' n : ℤ, ENNReal.ofReal (weight (-1) n)).toReal, ENNReal.toReal_nonneg, fun f y => ?_⟩
    have h1 := enorm_sq_le_energy (by norm_num : (1 : ℝ) / 2 < 1) (f := complexTest f)
      (energy_test_ne_top 1 f) y
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (tsum_weight_neg_ne_top (by norm_num))
      (energy_test_ne_top 1 f)) h1
    rw [ENNReal.toReal_mul] at h2
    simpa [complexTest, normSq] using h2
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * (T / (2 * Real.pi))⁻¹ ^ 2, by positivity, fun f y => ?_⟩
    obtain ⟨f', hf'⟩ := exists_hasDerivAt f
    have h1 : deriv (fun z : ℝ => f.1 z) = fun z : ℝ => f'.1 z := funext fun z => (hf' z).deriv
    rw [iteratedDeriv_succ', h1]
    refine (h f' y).trans ?_
    have h2 := normSq_eq hf' (j + 1)
    have hT0 : 0 < T / (2 * Real.pi) := div_pos hT.out (by positivity)
    rw [Nat.cast_succ, h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hT0.ne', one_pow, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (normSq_nonneg _ _))

/-- The Sobolev norms of a smooth function are controlled by its derivatives. -/
theorem exists_normSq_le (T : ℝ) [hT : Fact (0 < T)] (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : testFunctions T) (M : ℝ), 0 ≤ M →
      (∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j (fun z : ℝ => f.1 z) y| ≤ M) →
        normSq k f ≤ C * M ^ 2 := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun f M hM h => ?_⟩
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (energy_zero_le (complexTest f))
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    rw [Nat.cast_zero, one_mul]
    refine h1.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousMap.norm_le _ hM).2 fun x => ?_) 2)
    induction x using QuotientAddGroup.induction_on with
    | H y => simpa [complexTest] using h 0 le_rfl y
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C + (T / (2 * Real.pi)) ^ 2 * C, by positivity, fun f M hM hf => ?_⟩
    obtain ⟨f', hf'⟩ := exists_hasDerivAt f
    have h1 : deriv (fun z : ℝ => f.1 z) = fun z : ℝ => f'.1 z := funext fun z => (hf' z).deriv
    rw [Nat.cast_succ, normSq_eq hf' k, add_mul, mul_assoc]
    refine add_le_add (h f M hM fun j hj => hf j (hj.trans (Nat.le_succ k)))
      (mul_le_mul_of_nonneg_left (h f' M hM fun j hj y => ?_) (sq_nonneg _))
    rw [← h1, ← iteratedDeriv_succ']
    exact hf (j + 1) (Nat.succ_le_succ hj) y

/-! ### Trigonometric functions -/

omit hT in
/-- The exponentials are smooth. -/
theorem contDiff_fourier (n : ℤ) : ContDiff ℝ ∞ fun y : ℝ => (fourier n (y : AddCircle T) : ℂ) := by
  simp only [fourier_coe_apply]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).cexp

/-- The function `cos (2 π n y / T)`. -/
def cosTest (T : ℝ) [Fact (0 < T)] (n : ℤ) : testFunctions T :=
  ⟨⟨fun x => (fourier n x).re, Complex.continuous_re.comp (map_continuous _)⟩,
    Complex.reCLM.contDiff.comp (contDiff_fourier n)⟩

/-- The function `sin (2 π n y / T)`. -/
def sinTest (T : ℝ) [Fact (0 < T)] (n : ℤ) : testFunctions T :=
  ⟨⟨fun x => (fourier n x).im, Complex.continuous_im.comp (map_continuous _)⟩,
    Complex.imCLM.contDiff.comp (contDiff_fourier n)⟩

/-- The coefficients of a combination of two exponentials. -/
theorem fourierCoeff_add_fourier (c d : ℂ) (n m : ℤ) :
    fourierCoeff (fun x : AddCircle T => c * fourier n x + d * fourier (-n) x) m =
      c * (if m = n then 1 else 0) + d * if m = -n then 1 else 0 := by
  have hi : ∀ φ : C(AddCircle T, ℂ), Integrable φ haarAddCircle := fun φ =>
    (map_continuous φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := congrFun (fourierCoeff.add (hi (c • fourier n)) (hi (d • fourier (-n)))) m
  simp only [ContinuousMap.coe_smul, Pi.add_apply, fourierCoeff.const_smul, fourierCoeff_fourier,
    Pi.single_apply, smul_eq_mul] at h
  exact h

/-- The coefficients of a cosine. -/
theorem coeff_ofTest_cos (hs : 1 / 2 < s) (n m : ℤ) : coeff (ofTest hs (cosTest T n)) m =
    1 / 2 * (if m = n then 1 else 0) + 1 / 2 * if m = -n then 1 else 0 := by
  rw [← fourierCoeff_add_fourier (T := T)]
  refine congrArg (fourierCoeff · m) (funext fun x => ?_)
  show (((fourier n x).re : ℝ) : ℂ) = _
  rw [fourier_neg, Complex.re_eq_add_conj]
  ring

/-- The coefficients of a sine. -/
theorem coeff_ofTest_sin (hs : 1 / 2 < s) (n m : ℤ) : coeff (ofTest hs (sinTest T n)) m =
    -Complex.I / 2 * (if m = n then 1 else 0) + Complex.I / 2 * if m = -n then 1 else 0 := by
  rw [← fourierCoeff_add_fourier (T := T)]
  refine congrArg (fourierCoeff · m) (funext fun x => ?_)
  show (((fourier n x).im : ℝ) : ℂ) = _
  rw [fourier_neg, Complex.im_eq_sub_conj]
  field_simp
  linear_combination (fourier n x - (starRingEnd ℂ) (fourier n x)) * Complex.I_sq

end SobolevCircle
