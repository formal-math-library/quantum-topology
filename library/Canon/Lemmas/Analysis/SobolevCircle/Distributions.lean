/-
Sobolev spaces on the circle as spaces of distributions.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Mean
import Canon.Lemmas.Analysis.SobolevCircle.TestFunctions

/-!
# Distributions on the circle

The elements of the Sobolev spaces on the circle are given by their Fourier coefficients.  They are
the distributions whose Fourier coefficients are square summable with the weight.

## Main definitions

* `SobolevCircle.sobolevDistributions`: distributions of class `H^r` with values in a vector space.

## Main results

* `SobolevCircle.Space.range_pairing`, `SobolevCircle.Vec.range_pairing`: the comparison.
-/

open Filter Function Topology Module MeasureTheory AddCircle
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace SobolevCircle

open Space

section Distributions

variable (T : ℝ) [hT : Fact (0 < T)] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The distributions of class `H^r` on the circle of length `T` with values in `V`: the linear maps
on the smooth functions that are bounded by finitely many derivatives, and whose Fourier
coefficients are square summable with the weight `(1 + n^2)^r`. -/
def sobolevDistributions (r : ℝ) : Submodule ℝ (testFunctions T →ₗ[ℝ] V) where
  carrier := {u | (∃ (k : ℕ) (C : ℝ), ∀ (f : testFunctions T) (M : ℝ),
      (∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j (fun z : ℝ => f.1 z) y| ≤ M) → ‖u f‖ ≤ C * M) ∧
    ∑' n : ℤ, ENNReal.ofReal (weight r n) *
      (‖u (cosTest T n)‖ₑ ^ 2 + ‖u (sinTest T n)‖ₑ ^ 2) ≠ ⊤}
  add_mem' := by
    rintro u v ⟨⟨k, C, hC⟩, hu⟩ ⟨⟨l, D, hD⟩, hv⟩
    refine ⟨⟨max k l, C + D, fun f M h => ?_⟩, ?_⟩
    · rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (hC f M fun j hj => h j (hj.trans (le_max_left _ _)))
        (hD f M fun j hj => h j (hj.trans (le_max_right _ _))))
    · have key : ∀ a b : V, ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := fun a b =>
        (pow_le_pow_left₀ zero_le (enorm_add_le a b) 2).trans (by
          simp only [enorm_eq_nnnorm]
          exact_mod_cast add_sq_le (a := ‖a‖₊) (b := ‖b‖₊))
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.2 ⟨hu, hv⟩)) ?_ (b := 2 * (_ + _))
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← mul_add, mul_left_comm]
      refine mul_le_mul_right (α := ℝ≥0∞) ?_ _
      refine (add_le_add (key _ _) (key _ _)).trans_eq ?_
      ring
  zero_mem' := ⟨⟨0, 0, fun f M _ => by simp⟩, by simp⟩
  smul_mem' := by
    rintro c u ⟨⟨k, C, hC⟩, hu⟩
    refine ⟨⟨k, ‖c‖ * C, fun f M h => ?_⟩, ?_⟩
    · rw [LinearMap.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC f M h) (norm_nonneg c)
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ‖c‖ₑ ^ 2) (by simp) hu) ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => le_of_eq ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, enorm_smul, enorm_smul]
      ring

end Distributions

section Scalar

variable {T : ℝ} [hT : Fact (0 < T)] {r s t : ℝ}

/-- A natural number above the absolute value of the order and above one half. -/
theorem half_lt_order (r : ℝ) : 1 / 2 < ((⌈|r|⌉₊ + 1 : ℕ) : ℝ) := by
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ⌈|r|⌉₊]

/-- A natural number above the absolute value of the order. -/
theorem abs_le_order (r : ℝ) : |r| ≤ ((⌈|r|⌉₊ + 1 : ℕ) : ℝ) := by
  push_cast
  linarith [Nat.le_ceil |r|]

/-- The distribution of an element: a smooth function is paired with it by the integral of the
product. -/
def Space.pairing (T : ℝ) [hT : Fact (0 < T)] (r : ℝ) : Space r →ₗ[ℝ] testFunctions T →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun a f => T * constCoeff (mul (half_lt_order r) (abs_le_order r)
      (ofTest (half_lt_order r) f) a))
    (fun a b f => by rw [map_add, map_add, mul_add]) (fun c a f => by simp [mul_left_comm])
    (fun a f g => by simp [mul_add]) fun c a f => by simp [mul_left_comm]

/-- The coefficients of the element of a smooth function. -/
theorem Space.coeff_ofTest (hs : 1 / 2 < s) (f : testFunctions T) (n : ℤ) :
    coeff (ofTest hs f) n = fourierCoeff (fun x => (f.1 x : ℂ)) n :=
  rfl

/-- The pairing in Fourier coefficients. -/
theorem Space.ofReal_pairing (a : Space r) (f : testFunctions T) : ((pairing T r a f : ℝ) : ℂ) =
    T * ∑' n : ℤ, fourierCoeff (fun x => (f.1 x : ℂ)) n * coeff a (-n) := by
  show ((T * constCoeff (mul _ _ _ a) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, ofReal_constCoeff, coeff_mul]
  simp only [coeff_ofTest, zero_sub]

/-- The pairing in any order in which the product exists. -/
theorem Space.pairing_eq (hs : 1 / 2 < s) (hr : |r| ≤ s) (a : Space r) (f : testFunctions T) :
    pairing T r a f = T * constCoeff (mul hs hr (ofTest hs f) a) := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_pairing, Complex.ofReal_mul, ofReal_constCoeff, coeff_mul]
  simp only [coeff_ofTest, zero_sub]

/-- A sum with two terms. -/
theorem tsum_two_mul (c d : ℂ) (n : ℤ) (g : ℤ → ℂ) :
    ∑' m, (c * (if m = n then 1 else 0) + d * if m = -n then 1 else 0) * g m =
      c * g n + d * g (-n) := by
  rw [← ((hasSum_ite_eq n (c * g n)).add (hasSum_ite_eq (-n) (d * g (-n)))).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [add_mul]
  refine congrArg₂ _ ?_ ?_
  · split_ifs with h
    · rw [h, mul_one]
    · simp
  · split_ifs with h
    · rw [h, mul_one]
    · simp

/-- The pairing with a cosine is the real part of a coefficient. -/
theorem Space.pairing_cosTest (a : Space r) (n : ℤ) :
    pairing T r a (cosTest T n) = T * (coeff a n).re := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_pairing]
  simp only [← coeff_ofTest one_half_lt_one, coeff_ofTest_cos]
  rw [tsum_two_mul, neg_neg, ← conj_coeff, Complex.ofReal_mul, Complex.re_eq_add_conj]
  ring

/-- The pairing with a sine is the imaginary part of a coefficient. -/
theorem Space.pairing_sinTest (a : Space r) (n : ℤ) :
    pairing T r a (sinTest T n) = -(T * (coeff a n).im) := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_pairing]
  simp only [← coeff_ofTest one_half_lt_one, coeff_ofTest_sin]
  rw [tsum_two_mul, neg_neg, ← conj_coeff, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.im_eq_sub_conj]
  field_simp
  linear_combination T * (coeff a n - (starRingEnd ℂ) (coeff a n)) * Complex.I_sq

/-- An element is determined by its distribution. -/
theorem Space.pairing_injective : Injective (pairing T r) := fun a b hab => by
  have hT0 : T ≠ 0 := hT.out.ne'
  refine coeff_injective (funext fun n => Complex.ext ?_ ?_)
  · have h := LinearMap.congr_fun hab (cosTest T n)
    rw [pairing_cosTest, pairing_cosTest] at h
    exact mul_left_cancel₀ hT0 h
  · have h := LinearMap.congr_fun hab (sinTest T n)
    rw [pairing_sinTest, pairing_sinTest] at h
    exact mul_left_cancel₀ hT0 (neg_injective h)

/-- The square of the absolute value in real and imaginary part. -/
theorem enorm_re_sq_add_enorm_im_sq (z : ℂ) : ‖z.re‖ₑ ^ 2 + ‖z.im‖ₑ ^ 2 = ‖z‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The pairing is a distribution of the class. -/
theorem Space.pairing_mem (a : Space r) : pairing T r a ∈ sobolevDistributions T ℝ r := by
  obtain ⟨C, hC0, hC⟩ := exists_normSq_le T (⌈|r|⌉₊ + 1)
  set m := mul (half_lt_order r) (abs_le_order r)
  refine ⟨⟨⌈|r|⌉₊ + 1, T * (‖constCoeff (s := r)‖ * (‖m‖ * √C * ‖a‖)), fun f M h => ?_⟩, ?_⟩
  · have hM : 0 ≤ M := (abs_nonneg _).trans (h 0 (Nat.zero_le _) 0)
    have h1 : ‖ofTest (half_lt_order r) f‖ ≤ √C * M := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_ofTest_sq, ← Real.sqrt_sq hM, ← Real.sqrt_mul hC0]
      exact Real.sqrt_le_sqrt (hC f M hM h)
    show ‖T * constCoeff (m (ofTest _ f) a)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hT.out.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((constCoeff (s := r)).le_opNorm _).trans ?_) hT.out.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((m.le_opNorm₂ _ _).trans ?_) (norm_nonneg _)
    calc ‖m‖ * ‖ofTest _ f‖ * ‖a‖ ≤ ‖m‖ * (√C * M) * ‖a‖ := by gcongr
      _ = _ := by ring
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ‖T‖ₑ ^ 2) (by simp)
      (b := ‖a‖ₑ ^ 2) (by simp)) (le_of_eq ?_)
    rw [← tsum_weight_mul_enorm_sq_coeff, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [pairing_cosTest, pairing_sinTest, enorm_neg, enorm_mul, enorm_mul,
      ← enorm_re_sq_add_enorm_im_sq]
    ring

/-- A distribution is determined by its Fourier coefficients. -/
theorem eq_zero_of_mem {u : testFunctions T →ₗ[ℝ] ℝ} (hu : u ∈ sobolevDistributions T ℝ r)
    (hc : ∀ n, u (cosTest T n) = 0) (hs : ∀ n, u (sinTest T n) = 0) : u = 0 := by
  obtain ⟨⟨k, C, hC⟩, -⟩ := hu
  refine LinearMap.ext fun f => ?_
  set c : ℤ → ℂ := fourierCoeff fun x => (f.1 x : ℂ)
  let p : ℕ → testFunctions T := fun N => ∑ n ∈ Finset.Icc (-N : ℤ) N,
    ((c n).re • cosTest T n - (c n).im • sinTest T n)
  have hp : ∀ N, u (p N) = 0 := fun N => by simp [p, hc, hs]
  have hpt : ∀ {s : ℝ} (hs : 1 / 2 < s) (N : ℕ), ofTest hs (p N) = truncate N (ofTest hs f) := by
    intro s hs N
    refine coeff_injective (funext fun m => ?_)
    have hterm : ∀ n : ℤ, coeff (ofTest hs ((c n).re • cosTest T n - (c n).im • sinTest T n)) m =
        (if m = n then c n / 2 else 0) + if -m = n then c (-n) / 2 else 0 := fun n => by
      have h1 : c (-n) = conj (c n) := (conj_coeff (ofTest hs f) n).symm
      rw [map_sub, map_smul, map_smul, coeff_sub, coeff_smul, coeff_smul, coeff_ofTest_cos,
        coeff_ofTest_sin, h1]
      simp only [neg_eq_iff_eq_neg (a := m)]
      have h2 : c n = (c n).re + (c n).im * Complex.I := (Complex.re_add_im _).symm
      have h3 : conj (c n) = (c n).re - (c n).im * Complex.I := Complex.ext (by simp) (by simp)
      rw [h3]
      generalize (c n).re = x at *
      generalize (c n).im = y at *
      rw [h2]
      split_ifs <;> simp <;> ring
    rw [map_sum, coeff_sum, Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, coeff_truncate, neg_neg]
    have h1 : m ∈ Finset.Icc (-N : ℤ) N ↔ m.natAbs ≤ N := by rw [Finset.mem_Icc]; omega
    have h2 : -m ∈ Finset.Icc (-N : ℤ) N ↔ m.natAbs ≤ N := by rw [Finset.mem_Icc]; omega
    simp only [h1, h2]
    split_ifs
    · exact add_halves _
    · exact add_zero _
  choose D hD0 hD using exists_iteratedDeriv_le T
  have hlim : Tendsto (fun N => ∑ j ∈ Finset.range (k + 1), √(D j * normSq (j + 1) (f - p N))) atTop
      (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ j ∈ Finset.range (k + 1), √(D j * 0 ^ 2) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ => ((Real.continuous_sqrt.tendsto _).comp
      (Tendsto.const_mul _ ?_))
    have hj : 1 / 2 < ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_truncate (ofTest hj f))).pow 2
    refine h1.congr fun N => ?_
    rw [← hpt, norm_sub_rev, ← map_sub, norm_ofTest_sq]
  have hle : ∀ N, ‖u f‖ ≤ C * ∑ j ∈ Finset.range (k + 1), √(D j * normSq (j + 1) (f - p N)) := by
    intro N
    have := hC (f - p N) (∑ j ∈ Finset.range (k + 1), √(D j * normSq (j + 1) (f - p N))) ?_
    · simpa [hp] using this
    · intro j hj y
      refine (Real.abs_le_sqrt (hD j _ y)).trans (Finset.single_le_sum
        (f := fun j => √(D j * normSq (j + 1) (f - p N))) (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  have := ge_of_tendsto' (hlim.const_mul C) hle
  rw [mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- The cosines are even in the degree. -/
theorem cosTest_neg (n : ℤ) : cosTest T (-n) = cosTest T n :=
  Subtype.ext (ContinuousMap.ext fun x => by
    show (fourier (-n) x).re = (fourier n x).re
    rw [fourier_neg, Complex.conj_re])

/-- The sines are odd in the degree. -/
theorem sinTest_neg (n : ℤ) : sinTest T (-n) = -sinTest T n :=
  Subtype.ext (ContinuousMap.ext fun x => by
    show (fourier (-n) x).im = -(fourier n x).im
    rw [fourier_neg, Complex.conj_im])

/-- **The elements of the Sobolev space are the distributions of the class.** -/
theorem Space.range_pairing : LinearMap.range (pairing T r) = sobolevDistributions T ℝ r := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun a _ => pairing_mem a))
    fun u hu => ?_
  have hT0 : T ≠ 0 := hT.out.ne'
  let c : ℤ → ℂ := fun n => ⟨T⁻¹ * u (cosTest T n), -(T⁻¹ * u (sinTest T n))⟩
  let a : Space r := ofCoeff c (fun n => Complex.ext (by simp [c, cosTest_neg])
    (by simp [c, sinTest_neg])) (by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ‖T⁻¹‖ₑ ^ 2) (by simp) hu.2)
        (le_of_eq ?_)
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [← enorm_re_sq_add_enorm_im_sq, enorm_neg, enorm_mul, enorm_mul]
      ring)
  refine ⟨a, sub_eq_zero.1 (eq_zero_of_mem (Submodule.sub_mem _ (pairing_mem a) hu)
    (fun n => ?_) fun n => ?_)⟩
  · rw [LinearMap.sub_apply, pairing_cosTest, coeff_ofCoeff, mul_inv_cancel_left₀ hT0, sub_self]
  · rw [LinearMap.sub_apply, pairing_sinTest, coeff_ofCoeff, mul_neg, neg_neg,
      mul_inv_cancel_left₀ hT0, sub_self]

/-- The pairing with an element given by a function is the integral of the product. -/
theorem Space.pairing_incl (hs : 1 / 2 < s) (h : r ≤ s) (a : Space s) (f : testFunctions T) :
    pairing T r (incl h a) f = ∫ y in (0 : ℝ)..T, f.1 y * toFun (T := T) hs a y := by
  have h1 : pairing T r (incl h a) f = pairing T s a f :=
    Complex.ofReal_injective (by simp only [ofReal_pairing, coeff_incl])
  rw [h1, pairing_eq (half_lt_order s) (abs_le_order s), constCoeff_eq_integral (T := T) hs,
    mul_inv_cancel_left₀ hT.out.ne', toFun_mul, toFun_ofTest]
  rfl

/-- The pairing with a smooth function is continuous. -/
theorem Space.continuous_pairing (f : testFunctions T) :
    Continuous fun a : Space r => pairing T r a f :=
  continuous_const.mul (constCoeff.continuous.comp
    (mul (half_lt_order r) (abs_le_order r) (ofTest (half_lt_order r) f)).continuous)

end Scalar

section Valued

variable {T : ℝ} [hT : Fact (0 < T)] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r s : ℝ}

/-- A linear map of the values keeps the class. -/
theorem comp_mem_sobolevDistributions {u : testFunctions T →ₗ[ℝ] V}
    (hu : u ∈ sobolevDistributions T V r) (L : V →L[ℝ] W) :
    L.toLinearMap ∘ₗ u ∈ sobolevDistributions T W r := by
  obtain ⟨⟨k, C, hC⟩, hu⟩ := hu
  refine ⟨⟨k, ‖L‖ * C, fun f M h => ?_⟩, ?_⟩
  · rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC f M h) (norm_nonneg L))
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ‖L‖ₑ ^ 2) (by simp) hu) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [mul_left_comm, mul_add (‖L‖ₑ ^ 2), ← mul_pow, ← mul_pow]
    refine mul_le_mul_right (α := ℝ≥0∞) (add_le_add ?_ ?_) _
    · exact pow_le_pow_left₀ zero_le (L.le_opENorm _) 2
    · exact pow_le_pow_left₀ zero_le (L.le_opENorm _) 2

variable [FiniteDimensional ℝ V]

/-- The distribution of an element with values in a vector space. -/
def Vec.pairing (T : ℝ) [hT : Fact (0 < T)] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (r : ℝ) : Vec V r →ₗ[ℝ] testFunctions T →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a f => (coordEquiv V).symm fun i => Space.pairing T r (a i) f)
    (fun a b f => by rw [← map_add]; exact congrArg _ (funext fun i => by simp))
    (fun c a f => by rw [← map_smul]; exact congrArg _ (funext fun i => by simp))
    (fun a f g => by rw [← map_add]; exact congrArg _ (funext fun i => by simp))
    fun c a f => by rw [← map_smul]; exact congrArg _ (funext fun i => by simp)

/-- The coordinates of the pairing. -/
theorem Vec.coord_pairing (a : Vec V r) (f : testFunctions T) (i : Fin (finrank ℝ V)) :
    coordEquiv V (Vec.pairing T V r a f) i = Space.pairing T r (a i) f := by
  show coordEquiv V ((coordEquiv V).symm _) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- An element is determined by its distribution. -/
theorem Vec.pairing_injective : Injective (Vec.pairing T V r) := fun a b hab =>
  funext fun i => Space.pairing_injective (T := T) (LinearMap.ext fun f => by
    rw [← coord_pairing, ← coord_pairing, hab])

/-- **The elements of the Sobolev space with values in `V` are the distributions of the class.** -/
theorem Vec.range_pairing :
    LinearMap.range (Vec.pairing T V r) = sobolevDistributions T V r := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun a _ => ?_)) fun u hu => ?_
  · have : Vec.pairing T V r a = ∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ
        (finBasis ℝ V i)).toLinearMap ∘ₗ Space.pairing T r (a i)) := LinearMap.ext fun f => by
      show (finBasis ℝ V).equivFun.symm _ = _
      rw [Basis.equivFun_symm_apply]
      simp
    rw [Submodule.mem_comap, this]
    exact Submodule.sum_mem _ fun i _ => comp_mem_sobolevDistributions (Space.pairing_mem _) _
  · have h : ∀ i, ∃ a : Space r, Space.pairing T r a = ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (coordEquiv V).toContinuousLinearMap).toLinearMap ∘ₗ u := fun i => by
      rw [← LinearMap.mem_range, Space.range_pairing]
      exact comp_mem_sobolevDistributions hu _
    choose a ha using h
    exact ⟨a, LinearMap.ext fun f => (coordEquiv V).injective (funext fun i => by
      rw [Vec.coord_pairing, ha]
      rfl)⟩

/-- The pairing with a smooth function is continuous. -/
theorem Vec.continuous_pairing (f : testFunctions T) :
    Continuous fun a : Vec V r => Vec.pairing T V r a f :=
  (coordEquiv V).symm.continuous.comp
    (continuous_pi fun i => (Space.continuous_pairing f).comp (continuous_apply i))

/-- The pairing with an element given by a function is the integral of the product. -/
theorem Vec.pairing_incl (hs : 1 / 2 < s) (h : r ≤ s) (a : Vec V s) (f : testFunctions T) :
    Vec.pairing T V r (Vec.incl h a) f =
      ∫ y in (0 : ℝ)..T, f.1 y • Vec.vals hs a (y : AddCircle T) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine (coordEquiv V).injective (funext fun i => ?_)
  let π : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (coordEquiv V).toContinuousLinearMap
  have hi : IntervalIntegrable (fun y : ℝ => f.1 y • Vec.vals (T := T) hs a (y : AddCircle T))
      volume 0 T :=
    (((map_continuous f.1).smul (map_continuous _)).comp
      (AddCircle.continuous_mk' T)).intervalIntegrable _ _
  show _ = π (∫ y in (0 : ℝ)..T, f.1 y • Vec.vals hs a (y : AddCircle T))
  rw [← π.intervalIntegral_comp_comm hi, Vec.coord_pairing, Vec.incl_apply,
    Space.pairing_incl hs]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [map_smul, smul_eq_mul]
  exact congrArg _ (Vec.coord_vals hs a _ i).symm

end Valued

end SobolevCircle
