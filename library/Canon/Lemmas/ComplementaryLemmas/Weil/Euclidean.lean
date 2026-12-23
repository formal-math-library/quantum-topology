/-
The Weil representation of `SL(2, ℝ)` on the Schwartz functions of a Euclidean space.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Similitudes
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Weil representation of a Euclidean space

Let `V` be a Euclidean space of dimension `2m`. The group `SL(2, ℝ)` acts on the Schwartz functions
of `V`: `(1 z; 0 1)` multiplies with `exp(2πi z |x|²)`, `diag(a, a⁻¹)` sends `Φ` to `a ^ m Φ(a x)`,
and `(0 1; -1 0)` is a multiple of the Fourier transform at `2x`.

## Main definitions

* `ComplementaryLemmas.Weil.upperOperator`, `ComplementaryLemmas.Weil.torusOperator`,
  `ComplementaryLemmas.Weil.weylOperator`: the operators of the generators.

## Main results

* `ComplementaryLemmas.Weil.isWeylSystem`: the operators satisfy the relations of the generators.
* `ComplementaryLemmas.Weil.commutation_of_similitudes`: similitudes of `V` carry the representation to its
  conjugates.
* `ComplementaryLemmas.Weil.exists_representation_complex`: the case of the complex numbers.
-/

noncomputable section

open MeasureTheory SchwartzMap Complex Real Filter
open scoped ComplexConjugate FourierTransform RealInnerProductSpace Topology

namespace ComplementaryLemmas.Weil

theorem iteratedDeriv_cexp_mul_const (b : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => cexp (t * b)) = fun t : ℝ => b ^ n * cexp (t * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h1 : HasDerivAt (fun t : ℝ => cexp (t * b)) (cexp (t * b) * (1 * b)) t :=
      ((hasDerivAt_id (t : ℂ)).mul_const b).cexp.comp_ofReal
    rw [(h1.const_mul (b ^ n)).deriv]
    ring

/-- The function `exp(it)` has bounded derivatives. -/
theorem hasTemperateGrowth_cexp : (fun t : ℝ => cexp (t * I)).HasTemperateGrowth := by
  refine ⟨(Complex.ofRealCLM.contDiff.mul contDiff_const).cexp, fun n => ⟨0, 1, fun t => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mul_const]
  simp [Complex.norm_exp]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The function `exp(2πi z |x|²)`. -/
def phase (z : ℝ) (x : V) : ℂ := cexp ((2 * π * z * ‖x‖ ^ 2 : ℝ) * I)

theorem hasTemperateGrowth_phase (z : ℝ) : (phase z : V → ℂ).HasTemperateGrowth :=
  hasTemperateGrowth_cexp.comp
    ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq V))

variable (V) in
/-- The operator of `(1 z; 0 1)`: multiplication with `exp(2πi z |x|²)`. -/
def upperOperator (z : ℝ) : Module.End ℂ 𝓢(V, ℂ) := (smulLeftCLM ℂ (phase z : V → ℂ)).toLinearMap

theorem upperOperator_apply (z : ℝ) (Φ : 𝓢(V, ℂ)) (x : V) :
    upperOperator V z Φ x = phase z x * Φ x :=
  smulLeftCLM_apply_apply (hasTemperateGrowth_phase z) Φ x

open Classical in
variable (V) in
/-- The operator of `diag(a, a⁻¹)`: the function `a ^ m Φ(a x)`. -/
def torusOperator (m : ℕ) : ℝ →* Module.End ℂ 𝓢(V, ℂ) where
  toFun a := if h : a = 0 then 0 else ((a : ℂ) ^ m) •
    (compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := V) (Units.mk0 a h))).toLinearMap
  map_one' := by
    ext Φ x
    simp
    rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    ext Φ x
    simp only [mul_eq_zero, ha, hb, or_self, ↓reduceDIte, Complex.ofReal_mul, Units.mk0_mul,
      map_mul]
    change ((a : ℂ) * b) ^ m * Φ (a • b • x) = (a : ℂ) ^ m * ((b : ℂ) ^ m * Φ (b • a • x))
    rw [smul_comm a b x]
    ring

theorem torusOperator_apply (m : ℕ) {a : ℝ} (ha : a ≠ 0) (Φ : 𝓢(V, ℂ)) (x : V) :
    torusOperator V m a Φ x = (a : ℂ) ^ m * Φ (a • x) := by
  simp only [torusOperator, MonoidHom.coe_mk, OneHom.coe_mk, dif_neg ha]
  rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The operator of `(0 1; -1 0)`: the function `(2i) ^ m ∫ exp(4πi ⟨y, x⟩) Φ(y) dy`. -/
def weylOperator (m : ℕ) : Module.End ℂ 𝓢(V, ℂ) :=
  ((2 * I) ^ m) • (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (R₁ := ℝ) (M₁ := V) (Units.mk0 (2 : ℝ) two_ne_zero))).toLinearMap ∘ₗ
      FourierTransform.fourierInvₗ ℂ 𝓢(V, ℂ)

theorem weylOperator_apply (m : ℕ) (Φ : 𝓢(V, ℂ)) (x : V) :
    weylOperator V m Φ x = (2 * I) ^ m * 𝓕⁻ Φ ((2 : ℝ) • x) := rfl

theorem weylOperator_apply_eq_integral (m : ℕ) (Φ : 𝓢(V, ℂ)) (x : V) :
    weylOperator V m Φ x =
      (2 * I) ^ m * ∫ y, cexp ((4 * π * ⟪y, x⟫ : ℝ) * I) * Φ y := by
  rw [weylOperator_apply, fourierInv_coe, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [inner_smul_right, smul_eq_mul]
  ring_nf

variable {m : ℕ} (hV : Module.finrank ℝ V = 2 * m)

include hV in
/-- Integrals scale with the even dimension. -/
theorem integral_comp_smul_eq (f : V → ℂ) (a : ℝ) :
    ∫ x, f (a • x) = ((a : ℂ) ^ (2 * m))⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul, hV, abs_of_nonneg (inv_nonneg.2 ((even_two_mul m).pow_nonneg a)),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

include hV in
theorem weylOperator_mul_torusOperator {a : ℝ} (ha : a ≠ 0) :
    weylOperator V m * torusOperator V m a = torusOperator V m a⁻¹ * weylOperator V m := by
  ext Φ x
  have h1 := integral_comp_smul_eq hV (fun y => cexp ((4 * π * ⟪y, a⁻¹ • x⟫ : ℝ) * I) * Φ y) a
  have h2 : ∀ y : V, ⟪a • y, a⁻¹ • x⟫ = ⟪y, x⟫ := fun y => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ ha]
  simp only [h2] at h1
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  rw [Module.End.mul_apply, Module.End.mul_apply, torusOperator_apply m (inv_ne_zero ha),
    weylOperator_apply_eq_integral, weylOperator_apply_eq_integral]
  simp only [torusOperator_apply m ha, mul_left_comm _ ((a : ℂ) ^ m)]
  rw [integral_const_mul, h1, Complex.ofReal_inv]
  generalize ∫ y, cexp ((4 * π * ⟪y, a⁻¹ • x⟫ : ℝ) * I) * Φ y = J
  rw [inv_pow]
  field_simp
  ring

include hV in
theorem weylOperator_sq : weylOperator V m * weylOperator V m = torusOperator V m (-1) := by
  ext Φ x
  have h1 := integral_comp_smul_eq hV (fun y => cexp ((2 * π * ⟪y, x⟫ : ℝ) * I) * 𝓕⁻ Φ y) 2
  have h2 : ∫ y, cexp ((2 * π * ⟪y, x⟫ : ℝ) * I) * 𝓕⁻ Φ y = Φ (-x) := by
    have h3 : 𝓕 (𝓕⁻ Φ) (-x) = Φ (-x) := by rw [FourierTransform.fourier_fourierInv_eq]
    rw [← h3, fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [inner_neg_right]
  rw [h2] at h1
  have h3 : ∀ y : V, ⟪(2 : ℝ) • y, x⟫ = 2 * ⟪y, x⟫ := fun y => real_inner_smul_left _ _ _
  simp only [h3] at h1
  rw [Module.End.mul_apply, torusOperator_apply m (by norm_num), weylOperator_apply_eq_integral]
  simp only [weylOperator_apply, mul_left_comm _ ((2 * I) ^ m)]
  have h4 : ∫ y, cexp ((4 * π * ⟪y, x⟫ : ℝ) * I) * 𝓕⁻ Φ ((2 : ℝ) • y) =
      ((2 : ℝ) ^ (2 * m) : ℂ)⁻¹ * Φ (-x) := by
    rw [← h1]
    refine integral_congr_ae (.of_forall fun y => ?_)
    ring_nf
  have h5 : (2 * I) ^ m * (2 * I) ^ m = (-1) ^ m * ((2 : ℝ) ^ (2 * m) : ℂ) := by
    rw [← mul_pow, pow_mul, ← mul_pow, Complex.ofReal_ofNat]
    congr 1
    linear_combination (4 : ℂ) * I_mul_I
  rw [integral_const_mul, h4, ← mul_assoc, h5, neg_one_smul]
  simp [mul_assoc]

include hV in
/-- The integral of a Schwartz function against the inverse Fourier transform of a Gaussian. -/
theorem integral_gaussian_mul_fourierInv {b : ℂ} (hb : 0 < b.re) (Φ : 𝓢(V, ℂ)) (x : V) :
    ∫ u, cexp (-b * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫) * 𝓕⁻ Φ u =
      (π / b) ^ m * ∫ w, cexp (-π ^ 2 * ‖x + w‖ ^ 2 / b) * Φ w := by
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (2 * π * I) x
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := -innerₗ V) Real.continuous_fourierChar (by simpa using! continuous_inner.neg)
    (Φ.integrable (μ := volume)) hg
  have h2 : ∀ w, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ V).flip
      (fun u : V => cexp (-b * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫)) w =
        (π / b) ^ m * cexp (-π ^ 2 * ‖x + w‖ ^ 2 / b) := fun w => by
    have h4 := fourier_gaussian_innerProductSpace' hb x (-w)
    rw [hV, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, cpow_natCast,
      sub_neg_eq_add, Real.fourier_eq] at h4
    rw [← h4, VectorFourier.fourierIntegral]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp [real_inner_comm]
  have h3 : ∀ u, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ V) Φ u =
      𝓕⁻ Φ u := fun u => (congrFun (fourierInv_coe Φ) u).symm
  simp only [h2, h3, smul_eq_mul] at h1
  simp only [mul_comm _ (𝓕⁻ Φ _), h1, mul_left_comm _ ((π / b : ℂ) ^ m)]
  rw [integral_const_mul]
  simp only [mul_comm]

/-- The integral of a Schwartz function against exponentials of non-positive real part is
continuous in the exponent. -/
theorem tendsto_integral_cexp_mul {e : ℝ → V → ℂ} (he : ∀ ε, Continuous (e ε))
    (hlim : ∀ v, Tendsto (fun ε => e ε v) (𝓝[>] 0) (𝓝 (e 0 v)))
    (hre : ∀ ε, 0 < ε → ∀ v, (e ε v).re ≤ 0) (Φ : 𝓢(V, ℂ)) :
    Tendsto (fun ε => ∫ v, cexp (e ε v) * Φ v) (𝓝[>] 0) (𝓝 (∫ v, cexp (e 0 v) * Φ v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖Φ v‖)
    (.of_forall fun ε => ((he ε).cexp.mul Φ.continuous).aestronglyMeasurable) ?_
    Φ.integrable.norm (.of_forall fun v => ((hlim v).cexp.mul_const _))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine .of_forall fun v => ?_
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (hre ε hε v))

include hV in
/-- The integral of a Schwartz function against the inverse Fourier transform of an imaginary
Gaussian. -/
theorem integral_phase_mul_fourierInv {a : ℝ} (ha : a ≠ 0) (Φ : 𝓢(V, ℂ)) (x : V) :
    ∫ u, cexp (π * a / 2 * I * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫) * 𝓕⁻ Φ u =
      (2 * I / a) ^ m * ∫ w, cexp (-2 * π * I / a * ‖x + w‖ ^ 2) * Φ w := by
  let b : ℝ → ℂ := fun ε => ε - π * a / 2 * I
  have hb : ∀ ε, (b ε).re = ε := fun ε => by simp [b]
  have hb0 : b 0 ≠ 0 := by
    simp [b, ha, Real.pi_ne_zero]
  have hbt : Tendsto b (𝓝[>] 0) (𝓝 (b 0)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  have h1 := tendsto_integral_cexp_mul
    (e := fun ε (u : V) => -b ε * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫) (fun ε => by fun_prop)
    (fun u => (hbt.neg.mul_const _).add_const _) (fun ε hε u => by
      have h : (-b ε * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫).re = -(ε * ‖u‖ ^ 2) := by
        simp [← Complex.ofReal_pow, hb]
      rw [h]
      exact neg_nonpos.2 (by positivity)) (𝓕⁻ Φ)
  have h2 := tendsto_integral_cexp_mul
    (e := fun ε (w : V) => -π ^ 2 * ‖x + w‖ ^ 2 / b ε) (fun ε => by fun_prop)
    (fun u => tendsto_const_nhds.div hbt hb0) (fun ε hε w => by
      have h : (-π ^ 2 * ‖x + w‖ ^ 2 / b ε : ℂ).re =
          -(π ^ 2 * ‖x + w‖ ^ 2 * ε / Complex.normSq (b ε)) := by
        rw [show (-π ^ 2 * ‖x + w‖ ^ 2 : ℂ) = (-π ^ 2 * ‖x + w‖ ^ 2 : ℝ) by push_cast; ring,
          Complex.div_re, hb, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h]
      exact neg_nonpos.2 (div_nonneg (by positivity) (Complex.normSq_nonneg _))) Φ
  have h3 : Tendsto (fun ε => (π / b ε) ^ m * ∫ w, cexp (-π ^ 2 * ‖x + w‖ ^ 2 / b ε) * Φ w) (𝓝[>] 0)
      (𝓝 (∫ u, cexp (-b 0 * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫) * 𝓕⁻ Φ u)) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_gaussian_mul_fourierInv hV (by rwa [hb]) Φ x
  have h4 := tendsto_nhds_unique h3 (((tendsto_const_nhds.div hbt hb0).pow m).mul h2)
  have hb1 : -b 0 = π * a / 2 * I := by simp [b]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hb2 : π / b 0 = 2 * I / a := by
    rw [div_eq_div_iff hb0 ha', ← neg_neg (b 0), hb1]
    linear_combination (π * a : ℂ) * I_mul_I
  have hb3 : ∀ w, (-π ^ 2 * ‖x + w‖ ^ 2 / b 0 : ℂ) = -2 * π * I / a * ‖x + w‖ ^ 2 := fun w => by
    linear_combination (-π * ‖x + w‖ ^ 2 : ℂ) * hb2
  simpa only [hb1, hb2, hb3] using h4

include hV in
theorem weylOperator_mul_upperOperator_mul {a : ℝ} (ha : a ≠ 0) :
    weylOperator V m * upperOperator V a * weylOperator V m =
      upperOperator V (-a⁻¹) * weylOperator V m * torusOperator V m (-a) *
        upperOperator V (-a⁻¹) := by
  ext Φ x
  have h1 := integral_comp_smul_eq hV
    (fun u => cexp (π * a / 2 * I * ‖u‖ ^ 2 + 2 * π * I * ⟪x, u⟫) * 𝓕⁻ Φ u) 2
  rw [integral_phase_mul_fourierInv hV ha] at h1
  have h2 : ∀ y : V, cexp ((4 * π * ⟪y, x⟫ : ℝ) * I) * (phase a y * 𝓕⁻ Φ ((2 : ℝ) • y)) =
      cexp (π * a / 2 * I * ‖(2 : ℝ) • y‖ ^ 2 + 2 * π * I * ⟪x, (2 : ℝ) • y⟫) *
        𝓕⁻ Φ ((2 : ℝ) • y) := fun y => by
    rw [← mul_assoc, phase, ← Complex.exp_add, norm_smul, real_inner_smul_right, real_inner_comm]
    congr 2
    push_cast
    rw [Real.norm_ofNat]
    push_cast
    ring
  have h3 : ∀ w : V, phase (-a⁻¹) x * (cexp ((4 * π * ⟪w, (-a)⁻¹ • x⟫ : ℝ) * I) *
      (phase (-a⁻¹) w * Φ w)) = cexp (-2 * π * I / a * ‖x + w‖ ^ 2) * Φ w := fun w => by
    have h4 : (‖x + w‖ ^ 2 : ℂ) = ‖x‖ ^ 2 + 2 * ⟪w, x⟫ + ‖w‖ ^ 2 := by
      rw [real_inner_comm]
      exact_mod_cast norm_add_sq_real x w
    rw [h4, phase, phase, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      real_inner_smul_right]
    congr 2
    push_cast
    ring
  have h4 : ∫ w, cexp (-2 * π * I / a * ‖x + w‖ ^ 2) * Φ w = phase (-a⁻¹) x *
      ∫ w, cexp ((4 * π * ⟪w, (-a)⁻¹ • x⟫ : ℝ) * I) * (phase (-a⁻¹) w * Φ w) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w => (h3 w).symm)
  have h5 : (2 * I) ^ m * (2 * I) ^ m * (((2 : ℝ) : ℂ) ^ (2 * m))⁻¹ * (2 * I / a) ^ m =
      ((-a)⁻¹ : ℝ) ^ m * (2 * I) ^ m := by
    have h6 : (2 * I * (2 * I) * (((2 : ℝ) : ℂ) ^ 2)⁻¹ * (2 * I / a)) = ((-a)⁻¹ : ℝ) * (2 * I) := by
      rw [mul_mul_mul_comm, I_mul_I]
      push_cast
      ring
    rw [pow_mul, ← inv_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, h6]
  rw [mul_assoc (upperOperator V _), weylOperator_mul_torusOperator hV (neg_ne_zero.2 ha)]
  simp only [Module.End.mul_apply]
  rw [upperOperator_apply, torusOperator_apply m (inv_ne_zero (neg_ne_zero.2 ha)),
    weylOperator_apply_eq_integral, weylOperator_apply_eq_integral]
  simp only [upperOperator_apply, weylOperator_apply, mul_left_comm _ ((2 * I) ^ m), h2]
  rw [integral_const_mul, h1, h4]
  linear_combination (phase (-a⁻¹) x *
      ∫ w, cexp ((4 * π * ⟪w, (-a)⁻¹ • x⟫ : ℝ) * I) * (phase (-a⁻¹) w * Φ w)) * h5

include hV in
/-- The operators satisfy the relations of the generators of `SL(2, ℝ)`. -/
theorem isWeylSystem :
    IsWeylSystem (upperOperator V) (torusOperator V m) (weylOperator V m) where
  zero := by
    ext Φ x
    simp [upperOperator_apply, phase]
  add z w := by
    ext Φ x
    rw [Module.End.mul_apply, upperOperator_apply, upperOperator_apply, upperOperator_apply,
      ← mul_assoc, phase, phase, phase, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  torus_mul {a} ha z := by
    ext Φ x
    rw [Module.End.mul_apply, Module.End.mul_apply, torusOperator_apply m ha, upperOperator_apply,
      upperOperator_apply, torusOperator_apply m ha, mul_left_comm, phase, phase, norm_smul]
    congr 3
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  weyl_mul := weylOperator_mul_torusOperator hV
  weyl_sq := weylOperator_sq hV
  weyl_mul_weyl := weylOperator_mul_upperOperator_mul hV

variable {g : V ≃L[ℝ] V} {ν : ℝ} (hν : 0 < ν) (hg : ∀ x y, ⟪g x, g y⟫ = ν * ⟪x, y⟫)

include hV hν hg in
/-- Integrals scale under similitudes. -/
theorem integral_comp_similitude (f : V → ℂ) : ∫ x, f (g x) = ((ν : ℂ) ^ m)⁻¹ * ∫ x, f x := by
  have hs : √ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  let e : V ≃ₗᵢ[ℝ] V := (g.toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ V (√ν)⁻¹ (inv_ne_zero hs))).isometryOfInner fun x y => by
      change ⟪(√ν)⁻¹ • g x, (√ν)⁻¹ • g y⟫ = ⟪x, y⟫
      rw [real_inner_smul_left, real_inner_smul_right, hg, ← mul_assoc, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hν.le, inv_mul_cancel₀ hν.ne', one_mul]
  have he : ∀ x, √ν • e x = g x := fun x => smul_inv_smul₀ hs (g x)
  have h1 := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => f (√ν • x))
  simp only [he] at h1
  rw [h1, integral_comp_smul_eq hV, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hν.le]

include hV in
/-- **A group of similitudes carries the Weil representation to its conjugates**: the operator of
`g` goes to the operator of `d g d⁻¹` for `d = diag(ν h, 1)`, where `ν h` is the factor of `h`. -/
theorem commutation_of_similitudes {H : Type*} [Group H] {ν : H →* ℝˣ} (hν : ∀ h, 0 < (ν h : ℝ))
    {σ : H → V ≃L[ℝ] V} (hσ : ∀ h x y, ⟪σ h x, σ h y⟫ = ν h * ⟪x, y⟫)
    {ρ : Representation ℂ H 𝓢(V, ℂ)} (hρ : ∀ h Φ x, ρ h Φ x = Φ (σ h x))
    {r : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℝ) 𝓢(V, ℂ)}
    (hu : ∀ z, r (upper z) = upperOperator V z)
    (ht : ∀ a : ℝˣ, r (torus a) = torusOperator V m a) (hw : r (weyl ℝ) = weylOperator V m)
    (h : H) (g) : ρ h * r g = r (conjDiag (ν h) g) * ρ h := by
  refine commutation_of_generators (fun h z => ?_) (fun h a => ?_) (fun h => ?_) h g
  · ext Φ x
    rw [hu, hu, Module.End.mul_apply, Module.End.mul_apply, hρ, upperOperator_apply,
      upperOperator_apply, hρ, phase, phase, ← real_inner_self_eq_norm_sq, hσ,
      real_inner_self_eq_norm_sq]
    congr 3
    push_cast
    ring
  · ext Φ x
    rw [ht, Module.End.mul_apply, Module.End.mul_apply, hρ, torusOperator_apply m a.ne_zero,
      torusOperator_apply m a.ne_zero, hρ, (σ h).map_smul]
  · ext Φ x
    have h1 := integral_comp_similitude hV (hν h) (hσ h)
      (fun y => cexp ((4 * π * ⟪y, σ h x⟫ : ℝ) * I) * Φ y)
    have h2 : ((ν h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ν h).ne_zero
    rw [hw, ht, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hρ,
      torusOperator_apply m (ν h).ne_zero, weylOperator_apply_eq_integral,
      weylOperator_apply_eq_integral]
    simp only [hρ, inner_smul_right, ← hσ]
    rw [h1]
    field_simp

/-- **The Weil representation of the complex numbers**: a representation of `SL(2, ℝ)` on the
Schwartz functions of `ℂ`, which the translations by the units of `ℂ` carry to its conjugates. -/
theorem exists_representation_complex {ν : ℂˣ →* ℝˣ} (hν : ∀ h, (ν h : ℝ) = ‖(h : ℂ)‖ ^ 2) :
    ∃ (r : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℝ) 𝓢(ℂ, ℂ))
      (ρ : Representation ℂ ℂˣ 𝓢(ℂ, ℂ)),
      (∀ z Φ x, r (upper z) Φ x = cexp (2 * π * I * z * ‖x‖ ^ 2) * Φ x) ∧
      (∀ (a : ℝˣ) Φ x, r (torus a) Φ x = a * Φ (a * x)) ∧
      (∀ Φ x, r (weyl ℝ) Φ x = 2 * I * ∫ y, Φ y * cexp (4 * π * I * (conj x * y).re)) ∧
      (∀ h Φ x, ρ h Φ x = Φ (x * h)) ∧ ∀ h g, ρ h * r g = r (conjDiag (ν h) g) * ρ h := by
  have hV : Module.finrank ℝ ℂ = 2 * 1 := Complex.finrank_real_complex
  obtain ⟨r, ⟨hu, ht, hw⟩, -⟩ := (isWeylSystem hV).existsUnique_representation
  let σ : ℂˣ →* ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft
  let ρ : Representation ℂ ℂˣ 𝓢(ℂ, ℂ) :=
    { toFun h := (compCLMOfContinuousLinearEquiv ℂ (σ h)).toLinearMap
      map_one' := by
        ext Φ x
        exact congrArg Φ (one_mul x)
      map_mul' h h' := by
        ext Φ x
        exact congrArg Φ ((mul_assoc _ _ x).trans (mul_left_comm (h : ℂ) h' x)) }
  refine ⟨r, ρ, fun z Φ x => ?_, fun a Φ x => ?_, fun Φ x => ?_,
    fun h Φ x => congrArg Φ (mul_comm (h : ℂ) x), commutation_of_similitudes hV (σ := σ)
      (fun h => ?_) (fun h x y => ?_) (fun h Φ x => rfl) hu ht hw⟩
  · rw [hu, upperOperator_apply, phase]
    congr 2
    push_cast
    ring
  · rw [ht, torusOperator_apply 1 a.ne_zero, pow_one, Complex.real_smul]
  · rw [hw, weylOperator_apply_eq_integral, pow_one]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    change cexp ((4 * π * ⟪y, x⟫ : ℝ) * I) * Φ y = Φ y * cexp (4 * π * I * (conj x * y).re)
    rw [mul_comm, real_inner_comm, Complex.inner, mul_comm y]
    congr 2
    push_cast
    ring
  · rw [hν]
    exact pow_pos (norm_pos_iff.2 h.ne_zero) 2
  · change ⟪(h : ℂ) * x, (h : ℂ) * y⟫ = ν h * ⟪x, y⟫
    rw [Complex.inner, Complex.inner, map_mul, mul_mul_mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← hν, Complex.re_ofReal_mul]

end ComplementaryLemmas.Weil

end
