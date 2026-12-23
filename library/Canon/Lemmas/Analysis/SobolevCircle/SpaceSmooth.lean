/-
Products and smooth composition on the Sobolev spaces of the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Composition
import Canon.Lemmas.Analysis.SobolevCircle.Space
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Products and composition on Sobolev spaces of the circle

For `s > 1/2` and `|t| ≤ s` multiplication is a bounded bilinear map from the spaces of order `s`
and `t` to that of order `t`, and composition with a smooth function of several variables is a
smooth map of the spaces of order `s`.

## Main definitions

* `SobolevCircle.Space.mul`: multiplication.
* `SobolevCircle.Space.comp`: composition with a smooth function.

## Main results

* `SobolevCircle.Space.hasFDerivAt_comp`, `SobolevCircle.Space.contDiff_comp`: composition is
  smooth.
-/

open MeasureTheory AddCircle Filter
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff

noncomputable section

namespace SobolevCircle

/-- A norm bound from a bound on squares in `[0, ∞]`. -/
theorem norm_le_sqrt_mul {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {C : ℝ≥0} {x : V} {y : W} (h : ‖x‖ₑ ^ 2 ≤ (C : ℝ≥0∞) * ‖y‖ₑ ^ 2) :
    ‖x‖ ≤ √C * ‖y‖ := by
  have h' := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, ENNReal.coe_toReal] at h'
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul C.coe_nonneg]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 h'

namespace Space

variable {s t : ℝ}

/-- The convolution of the coefficients. -/
def convolution (a : Space s) (b : Space t) (n : ℤ) : ℂ :=
  ∑' k, coeff a k * coeff b (n - k)

/-- The sums of the absolute values in a convolution are weighted square summable. -/
theorem exists_energy_convolution_le (hs : 1 / 2 < s) (ht : |t| ≤ s) :
    ∃ C : ℝ≥0, ∀ (a : Space s) (b : Space t),
      ∑' n, ENNReal.ofReal (weight t n) * (∑' k, ‖coeff a k‖ₑ * ‖coeff b (n - k)‖ₑ) ^ 2 ≤
        C * ‖a‖ₑ ^ 2 * ‖b‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_tsum_weight_mul_conv_sq_le hs ht
  refine ⟨C, fun a b =>
    (hC (fun k => ‖coeff a k‖ₑ) fun k => ‖coeff b k‖ₑ).trans (le_of_eq ?_)⟩
  rw [tsum_weight_mul_enorm_sq_coeff, tsum_weight_mul_enorm_sq_coeff]

/-- The convolution of the coefficients converges absolutely. -/
theorem summable_convolution (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Space s) (b : Space t) (n : ℤ) :
    Summable fun k => coeff a k * coeff b (n - k) := by
  obtain ⟨C, hC⟩ := exists_energy_convolution_le hs ht
  refine Summable.of_norm ?_
  have h : ∑' k, ‖coeff a k‖ₑ * ‖coeff b (n - k)‖ₑ ≠ ⊤ := fun h => by
    have h2 := (ENNReal.le_tsum n).trans (hC a b)
    rw [h, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simpa using weight_pos t n)] at h2
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)) (by simp)
      (top_le_iff.1 h2)
  simpa [enorm_mul] using ENNReal.summable_toReal h

/-- Multiplication, as a map to the space of order `t`. -/
def mulElem (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Space s) (b : Space t) : Space t :=
  ofCoeff (convolution a b) (fun n => by
    rw [convolution, convolution, Complex.conj_tsum]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply, map_mul, conj_coeff, neg_neg]
    rw [show -(n - -k) = -n - k by ring]) (by
    obtain ⟨C, hC⟩ := exists_energy_convolution_le hs ht
    refine ne_top_of_le_ne_top (b := C * ‖a‖ₑ ^ 2 * ‖b‖ₑ ^ 2) (by simp [ENNReal.mul_eq_top])
      (le_trans (ENNReal.tsum_le_tsum fun n => ?_) (hC a b))
    gcongr
    exact enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun k => enorm_mul _ _)))

/-- **Multiplication** `H^s × H^t → H^t`. -/
def mul (hs : 1 / 2 < s) (ht : |t| ≤ s) : Space s →L[ℝ] Space t →L[ℝ] Space t :=
  LinearMap.mkContinuousOfExistsBound₂ (LinearMap.mk₂ ℝ (mulElem hs ht)
    (fun a a' b => coeff_injective (funext fun n => by
      simp [mulElem, convolution, add_mul,
        (summable_convolution hs ht a b n).tsum_add (summable_convolution hs ht a' b n)]))
    (fun c a b => coeff_injective (funext fun n => by
      simp [mulElem, convolution, mul_assoc, tsum_mul_left]))
    (fun a b b' => coeff_injective (funext fun n => by
      simp [mulElem, convolution, mul_add,
        (summable_convolution hs ht a b n).tsum_add (summable_convolution hs ht a b' n)]))
    (fun c a b => coeff_injective (funext fun n => by
      simp [mulElem, convolution, mul_left_comm, tsum_mul_left])))
    (by
      obtain ⟨C, hC⟩ := exists_energy_convolution_le hs ht
      refine ⟨√C, fun a b => ?_⟩
      rw [LinearMap.mk₂_apply, mul_assoc, ← norm_norm a, ← norm_norm b, ← norm_mul]
      refine norm_le_sqrt_mul ?_
      rw [enorm_mul, enorm_norm, enorm_norm, mul_pow, ← mul_assoc,
        ← tsum_weight_mul_enorm_sq_coeff]
      refine (ENNReal.tsum_le_tsum fun n => ?_).trans (hC a b)
      rw [mulElem, coeff_ofCoeff]
      gcongr
      exact enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun k => enorm_mul _ _)))

/-- The coefficients of a product are the convolution. -/
theorem coeff_mul (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Space s) (b : Space t) (n : ℤ) :
    coeff (mul hs ht a b) n = ∑' k, coeff a k * coeff b (n - k) := by
  show coeff (mulElem hs ht a b) n = _
  rw [mulElem, coeff_ofCoeff]
  rfl

variable {T : ℝ} [hT : Fact (0 < T)]

/-- For two orders above one half the product is the pointwise product of the functions. -/
theorem toFun_mul (hs : 1 / 2 < s) (ht : |t| ≤ s) (ht' : 1 / 2 < t) (a : Space s) (b : Space t) :
    toFun (T := T) ht' (mul hs ht a b) = toFun hs a * toFun ht' b := by
  ext x
  refine Complex.ofReal_injective ?_
  rw [ContinuousMap.mul_apply, Complex.ofReal_mul, ofReal_toFun, ofReal_toFun, ofReal_toFun]
  have key : toComplexFun (T := T) ht' (mul hs ht a b) =
      toComplexFun hs a * toComplexFun ht' b := by
    set f := toComplexFun (T := T) hs a * toComplexFun ht' b with hf
    have hc : ∀ n, fourierCoeff f n = coeff (mul hs ht a b) n := fun n => by
      have ha : Summable (fourierCoeff (toComplexFun (T := T) hs a)) :=
        (summable_coeff hs a).congr fun k => (fourierCoeff_toComplexFun hs a k).symm
      rw [hf, ← (hasSum_fourierCoeff_mul ha _ n).tsum_eq, coeff_mul]
      simp only [fourierCoeff_toComplexFun]
    refine ((hasSum_toComplexFun ht' _).unique ?_)
    have := hasSum_fourier_series_of_summable (f := f)
      ((summable_coeff ht' (mul hs ht a b)).congr fun n => (hc n).symm)
    simpa only [hc] using this
  exact congrArg (fun g : C(AddCircle T, ℂ) => g x) key

variable {ι : Type} [Fintype ι]

/-- The function of a tuple. -/
def tupleFun (hs : 1 / 2 < s) (a : ι → Space s) : C(AddCircle T, ι → ℝ) :=
  ⟨fun x i => toFun hs (a i) x, continuous_pi fun _ => map_continuous _⟩

omit [Fintype ι] in
/-- The components of the function of a tuple have the squared norms as energies. -/
theorem energy_component_tupleFun (hs : 1 / 2 < s) (a : ι → Space s) (i : ι) :
    energy (T := T) s (component (tupleFun hs a) i) = ‖a i‖ₑ ^ 2 :=
  energy_toFun hs (a i)

/-- The energies of the components are at most the square of the norm of the tuple. -/
theorem energy_component_tupleFun_le (hs : 1 / 2 < s) (a : ι → Space s) (i : ι) :
    energy (T := T) s (component (tupleFun hs a) i) ≤ ((‖a‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [energy_component_tupleFun, ENNReal.coe_pow]
  exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (nnnorm_le_pi_nnnorm a i)) 2

variable (T) in
/-- **Composition** with a smooth function of several variables. -/
def comp (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (a : ι → Space s) :
    Space s :=
  ofFun (T := T) ⟨fun x => f (tupleFun hs a x), hf.continuous.comp (map_continuous _)⟩ (by
    obtain ⟨C, hC⟩ := exists_energy_comp_le (T := T) hs hf (‖a‖₊ ^ 2)
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      (hC _ (energy_component_tupleFun_le hs a)))

/-- The values of a composition. -/
@[simp] theorem toFun_comp (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ι → Space s) (x : AddCircle T) :
    toFun hs (comp T hs hf a) x = f (tupleFun hs a x) := by
  rw [comp, toFun_ofFun]
  rfl

variable (T) in
/-- The linearisation of a composition at a tuple. -/
def compDeriv [DecidableEq ι] (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ι → Space s) : (ι → Space s) →L[ℝ] Space s :=
  ∑ i, (mul hs (abs_le.2 ⟨by linarith, le_rfl⟩) (comp T hs
    ((hf.fderiv_right (m := ∞) le_rfl).clm_apply
      (contDiff_const (c := (Pi.single i 1 : ι → ℝ)))) a)).comp (ContinuousLinearMap.proj i)

/-- **Composition is differentiable.** -/
theorem hasFDerivAt_comp [DecidableEq ι] (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ι → Space s) :
    HasFDerivAt (comp T hs hf) (compDeriv T hs hf a) a := by
  obtain ⟨C, hC⟩ := exists_energy_comp_taylor_le (T := T) hs hf ((‖a‖₊ + 1) ^ 2)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.isBigO_iff.2 ⟨√(C * Fintype.card ι ^ 2 : ℝ≥0), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ι → Space s) one_pos] with h hh
  have hh' : ‖h‖ ≤ 1 := (mem_ball_zero_iff.1 hh).le
  have hR : ∀ b : ι → Space s, ‖b‖₊ ≤ ‖a‖₊ + 1 → ∀ i,
      energy (T := T) s (component (tupleFun hs b) i) ≤ (((‖a‖₊ + 1) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    fun b hb i => (energy_component_tupleFun_le hs b i).trans
      (ENNReal.coe_le_coe.2 (pow_le_pow_left' hb 2))
  have hadd : tupleFun (T := T) hs (a + h) = tupleFun hs a + tupleFun hs h := by
    ext x i; simp [tupleFun]
  refine norm_le_sqrt_mul ?_
  rw [← energy_toFun (T := T) hs]
  refine le_trans (le_of_eq_of_le ?_ (hC (tupleFun hs a) (tupleFun hs h)
    (hR a le_self_add) (fun i => ?_))) ?_
  · congr 1
    funext x
    simp only [map_sub, ContinuousMap.sub_apply, toFun_comp, compDeriv,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, map_sum, ContinuousMap.sum_apply, toFun_mul hs _ hs,
      ContinuousMap.mul_apply, hadd, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      compTuple_apply, component_apply]
    rfl
  · rw [← hadd]
    refine hR (a + h) ((nnnorm_add_le a h).trans (add_le_add le_rfl ?_)) i
    exact_mod_cast hh'
  · rw [enorm_pow, enorm_norm]
    push_cast
    rw [mul_assoc]
    gcongr
    rw [← mul_pow]
    gcongr
    refine (Finset.sum_le_sum fun i _ => energy_component_tupleFun_le hs h i).trans (le_of_eq ?_)
    simp [enorm_eq_nnnorm]

/-- **Composition with a smooth function is smooth.** -/
theorem contDiff_comp (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (comp T hs hf) := by
  classical
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun a =>
      (hasFDerivAt_comp hs hf a).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨compDeriv T hs hf, ?_, hasFDerivAt_comp hs hf⟩
    exact ContDiff.sum fun i _ =>
      ((((mul hs (abs_le.2 ⟨by linarith, le_rfl⟩)).contDiff).comp (ih _)).clm_comp contDiff_const)

end Space

end SobolevCircle
