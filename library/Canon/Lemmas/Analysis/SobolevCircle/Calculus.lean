/-
Differential calculus on the Sobolev spaces of the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Primitive
import Canon.Lemmas.Analysis.SobolevCircle.SpaceSmooth
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Calculus on Sobolev spaces of the circle

Differentiation maps the space of order `s` to that of order `s - 1`; for `s > 1/2` it obeys the
Leibniz rule and the chain rule, the products with the space of order `s - 1` being those of
`SobolevCircle.Space.mul`.  Elements with finitely many coefficients are dense and the inclusion in
a space of lower order is compact.

## Main definitions

* `SobolevCircle.Space.deriv`: differentiation.
* `SobolevCircle.Space.truncate`: keeping the coefficients of degree at most `N`.

## Main results

* `SobolevCircle.Space.tendsto_truncate`: density.
* `SobolevCircle.Space.isCompactOperator_incl`: compactness of the inclusion.
* `SobolevCircle.Space.deriv_mul`, `SobolevCircle.Space.deriv_comp`: Leibniz and chain rule.
* `SobolevCircle.Space.eq_of_deriv_eq_zero`: an element with derivative zero is constant.
-/

open MeasureTheory AddCircle Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate Real ContDiff

noncomputable section

namespace SobolevCircle

namespace Space

variable {r s t : ℝ}

/-- The coefficients of zero. -/
@[simp] theorem coeff_zero (n : ℤ) : coeff (0 : Space s) n = 0 := by
  have h := coeff_smul (0 : ℝ) (0 : Space s) n
  rwa [zero_smul, zero_smul] at h

/-- The coefficients of a sum. -/
theorem coeff_sum {ι : Type*} (S : Finset ι) (a : ι → Space s) (n : ℤ) :
    coeff (∑ i ∈ S, a i) n = ∑ i ∈ S, coeff (a i) n :=
  map_sum ({ toFun := fun b : Space s => coeff b n
             map_zero' := coeff_zero n
             map_add' := fun b b' => coeff_add b b' n } : Space s →+ ℂ) a S

/-- The coefficients of a difference. -/
@[simp] theorem coeff_sub (a b : Space s) (n : ℤ) : coeff (a - b) n = coeff a n - coeff b n := by
  rw [eq_sub_iff_add_eq, ← coeff_add, sub_add_cancel]

section Deriv

variable (T : ℝ) [hT : Fact (0 < T)]

/-- **Differentiation** `H^s → H^(s - 1)`. -/
def deriv : Space s →L[ℝ] Space (s - 1) :=
  multiplier (fun n => 2 * π * I * n / T)
    (fun n => by simp [map_div₀, Complex.conj_ofReal, map_ofNat])
    (2 * π / T).toNNReal fun n => by
      rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hT.out.le),
        show weight s n = weight (s - 1) n * weight 1 n by rw [← weight_add, sub_add_cancel],
        show weight 1 n = 1 + (n : ℝ) ^ 2 from Real.rpow_one _]
      have hn : ‖(2 * π * I * n / T : ℂ)‖ = 2 * π / T * |(n : ℝ)| := by
        simp [abs_of_pos Real.pi_pos, abs_of_pos hT.out]
        ring
      rw [hn, mul_pow, sq_abs, mul_left_comm ((2 * π / T) ^ 2)]
      gcongr
      · exact (weight_pos _ _).le
      · linarith

/-- The coefficients of a derivative. -/
@[simp] theorem coeff_deriv (a : Space s) (n : ℤ) :
    coeff (deriv T a) n = 2 * π * I * n / T * coeff a n := by
  rw [deriv, coeff_multiplier]

/-- The primitive of the derivative is the element without its mean. -/
theorem coeff_primitive_deriv (a : Space s) (n : ℤ) :
    coeff (primitive T (deriv T a)) n = if n = 0 then 0 else coeff a n := by
  rw [coeff_primitive, coeff_deriv]
  split_ifs with h
  · rfl
  have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.out.ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  field_simp

/-- The derivative of a primitive is the element without its mean. -/
theorem coeff_deriv_primitive (a : Space (s - 1)) (n : ℤ) :
    coeff (deriv T (primitive T a)) n = if n = 0 then 0 else coeff a n := by
  rw [coeff_deriv, coeff_primitive]
  split_ifs with h
  · simp
  have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.out.ne'
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  field_simp

/-- The derivative vanishes only on constants. -/
theorem eq_of_deriv_eq_zero (a : Space s) (ha : deriv T a = 0) (n : ℤ) (hn : n ≠ 0) :
    coeff a n = 0 := by
  have h := coeff_primitive_deriv T a n
  rw [ha, map_zero, if_neg hn] at h
  rw [← h]
  simp

end Deriv

section Truncate

/-- The element with the coefficients of degree at most `N`. -/
def truncate (N : ℕ) : Space s →L[ℝ] Space t :=
  multiplier (fun n => if n.natAbs ≤ N then 1 else 0)
    (fun n => by simp only [Int.natAbs_neg]; split_ifs <;> simp)
    (∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(weight t n / weight s n)).toNNReal fun n => by
      have hpos : 0 ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(weight t n / weight s n) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      rw [Real.coe_toNNReal _ hpos]
      split_ifs with hn
      · have hmem : n ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Finset.single_le_sum (fun m _ => Real.sqrt_nonneg (weight t m / weight s m)) hmem) 2
        rw [Real.sq_sqrt (div_nonneg (weight_pos _ _).le (weight_pos _ _).le),
          div_le_iff₀ (weight_pos _ _)] at h
        simpa using h
      · simpa using mul_nonneg (sq_nonneg _) (weight_pos s n).le

/-- The coefficients of a truncation. -/
@[simp] theorem coeff_truncate (N : ℕ) (a : Space s) (n : ℤ) :
    coeff (truncate N a : Space t) n = if n.natAbs ≤ N then coeff a n else 0 := by
  rw [truncate, coeff_multiplier, ite_mul, one_mul, zero_mul]

/-- A truncation in a lower order. -/
theorem incl_truncate (h : t ≤ r) (N : ℕ) (a : Space s) :
    incl h (truncate N a : Space r) = truncate N a :=
  coeff_injective (funext fun n => by simp)

/-- The norm of the part of degree above `N` in a lower order. -/
theorem norm_incl_sub_truncate_le (h : t ≤ s) (N : ℕ) (a : Space s) :
    ‖incl h a - (truncate N a : Space t)‖ ≤ √(weight (t - s) N) * ‖a‖ := by
  refine (norm_le_sqrt_mul (C := (weight (t - s) N).toNNReal) (y := a) ?_).trans_eq
    (by rw [Real.coe_toNNReal _ (weight_pos _ _).le])
  rw [← tsum_weight_mul_enorm_sq_coeff, ← tsum_weight_mul_enorm_sq_coeff,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hc : coeff (incl h a - (truncate N a : Space t)) n =
      if n.natAbs ≤ N then 0 else coeff a n := by
    rw [coeff_sub, coeff_incl, coeff_truncate]
    split_ifs <;> simp
  rw [hc]
  split_ifs with hn
  · simp
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (weight_pos _ _).le, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_mul (weight_pos _ _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show weight t n = weight (t - s) n * weight s n by rw [← weight_add, sub_add_cancel]]
  refine mul_le_mul_of_nonneg_right ?_ (weight_pos _ _).le
  show weight (t - s) n ≤ weight (t - s) N
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have hN : (N : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (Nat.le_of_not_le hn)
  have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
  rw [sq_abs] at this
  push_cast
  linarith

/-- **Elements with finitely many coefficients are dense.** -/
theorem tendsto_truncate (a : Space s) :
    Tendsto (fun N => (truncate N a : Space s)) atTop (𝓝 a) := by
  have hsum : Summable fun n : ℤ => weight s n * ‖coeff a n‖ ^ 2 := by
    refine (ENNReal.summable_toReal (f := fun n : ℤ => ENNReal.ofReal (weight s n) *
      ‖coeff a n‖ₑ ^ 2) (by rw [tsum_weight_mul_enorm_sq_coeff]; simp)).congr fun n => ?_
    simp [(weight_pos s n).le]
  have hnorm : ∀ N : ℕ, ‖(truncate N a : Space s) - a‖ ^ 2 =
      ∑' n : ℤ, if n.natAbs ≤ N then 0 else weight s n * ‖coeff a n‖ ^ 2 := fun N => by
    have h := congrArg ENNReal.toReal
      (tsum_weight_mul_enorm_sq_coeff ((truncate N a : Space s) - a))
    rw [ENNReal.tsum_toReal_eq fun n => by simp [ENNReal.mul_eq_top]] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
      ENNReal.toReal_ofReal (weight_pos _ _).le] at h
    rw [← h]
    refine tsum_congr fun n => ?_
    rw [coeff_sub, coeff_truncate]
    split_ifs <;> simp
  have hlim : Tendsto (fun N : ℕ => ‖(truncate N a : Space s) - a‖ ^ 2) atTop (𝓝 0) := by
    simp only [hnorm]
    have h0 : (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) := tsum_zero.symm
    conv_rhs => rw [h0]
    refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) (Eventually.of_forall ?_)
    · exact tendsto_atTop_of_eventually_const (i₀ := n.natAbs) fun N hN => by
        rw [if_pos hN]
    · intro N n
      split_ifs
      · simpa using mul_nonneg (weight_pos s n).le (sq_nonneg ‖coeff a n‖)
      · rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _ _).le (sq_nonneg _))]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

end Truncate

section Compact

variable (T : ℝ)

/-- **The inclusion in a space of lower order is compact.** -/
theorem isCompactOperator_incl (h : t < s) : IsCompactOperator (incl h.le : Space s → Space t) := by
  refine isCompactOperator_of_tendsto (l := (atTop : Filter ℕ))
    (F := fun N => (truncate N : Space s →L[ℝ] Space t)) ?_ (Eventually.of_forall fun N => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (g := fun N : ℕ => √(weight (t - s) N)) ?_
    · rw [norm_sub_rev]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun a =>
        norm_incl_sub_truncate_le h.le N a
    · rw [← Real.sqrt_zero]
      refine (Real.continuous_sqrt.tendsto 0).comp ?_
      have h1 : Tendsto (fun N : ℕ => 1 + (((N : ℤ) : ℝ)) ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (by
          simpa [Function.comp_def] using
            (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_natCast_atTop_atTop)
      have h2 := (tendsto_rpow_neg_atTop (sub_pos.2 h)).comp h1
      refine h2.congr fun N => ?_
      show _ = weight (t - s) N
      simp [weight, neg_sub]
  · let Φ : Space t →ₗ[ℝ] Finset.Icc (-(N : ℤ)) N → ℂ :=
      { toFun := fun a n => coeff a n
        map_add' := fun a b => funext fun n => coeff_add a b n
        map_smul' := fun c a => funext fun n => coeff_smul c a n }
    let L : Space s →L[ℝ] Space t := truncate N
    have hinj : Function.Injective (Φ.comp (LinearMap.range L.toLinearMap).subtype) := by
      rintro ⟨a, a', rfl⟩ ⟨b, b', rfl⟩ hab
      refine Subtype.ext (coeff_injective (funext fun n => ?_))
      show coeff (truncate N a' : Space t) n = coeff (truncate N b' : Space t) n
      by_cases hn : n.natAbs ≤ N
      · exact congrFun hab ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
      · simp [hn]
    have : FiniteDimensional ℝ (LinearMap.range L.toLinearMap) :=
      FiniteDimensional.of_injective _ hinj
    have hc := (isCompactOperator_of_locallyCompactSpace_dom
      (L.codRestrict (LinearMap.range L.toLinearMap) fun a => ⟨a, rfl⟩)).clm_comp
      (LinearMap.range L.toLinearMap).subtypeL
    exact hc

end Compact

section Products

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Multiplication commutes with the inclusions. -/
theorem incl_mul (hs : 1 / 2 < s) (ht : |t| ≤ s) (hr : |r| ≤ s) (h : t ≤ r) (a : Space s)
    (b : Space r) : incl h (mul hs hr a b) = mul hs ht a (incl h b) :=
  coeff_injective (funext fun n => by simp [coeff_mul])

/-- The function of an element with finitely many coefficients is differentiable. -/
theorem hasDerivAt_toFun (h1 : 1 / 2 < s - 1) (hs : 1 / 2 < s) (a : Space s) (y : ℝ) :
    HasDerivAt (fun z : ℝ => toFun (T := T) hs a z) (toFun h1 (deriv T a) (y : AddCircle T)) y := by
  have h := (hasDerivAt_primitive (T := T) h1 hs (deriv T a) y).const_add (constCoeff a)
  have h0 : constCoeff (deriv T a : Space (s - 1)) = 0 := Complex.ofReal_injective (by
    rw [ofReal_constCoeff, coeff_deriv]; simp)
  rw [h0, sub_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_add, ofReal_toFun, ofReal_toFun, ofReal_constCoeff]
  have hs1 := (ContinuousMap.evalCLM ℂ (z : AddCircle T)).hasSum
    (hasSum_toComplexFun (T := T) hs (primitive T (deriv T a)))
  have hs2 : HasSum (fun n : ℤ => if n = 0 then coeff a 0 else 0) (coeff a 0) :=
    hasSum_ite_eq 0 _
  refine HasSum.unique ?_ (hs2.add hs1)
  refine ((ContinuousMap.evalCLM ℂ (z : AddCircle T)).hasSum
    (hasSum_toComplexFun (T := T) hs a)).congr_fun fun n => ?_
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, coeff_primitive_deriv]
  split_ifs with hn
  · subst hn; simp
  · simp

variable (T) {ι : Type} [Fintype ι]

/-- A function of finite energy of a higher order, in a lower one. -/
theorem toFun_incl (hs : 1 / 2 < s) (hr : 1 / 2 < r) (h : s ≤ r) (a : Space r) :
    toFun (T := T) hs (incl h a) = toFun hr a := by
  ext x
  refine Complex.ofReal_injective ?_
  rw [ofReal_toFun, ofReal_toFun]
  refine congrArg (fun g : C(AddCircle T, ℂ) => g x) ((hasSum_toComplexFun hs _).unique ?_)
  simpa using hasSum_toComplexFun (T := T) hr a

/-- Composition commutes with the inclusions. -/
theorem incl_comp (hs : 1 / 2 < s) (hr : 1 / 2 < r) (h : s ≤ r) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ι → Space r) :
    incl h (comp T hr hf a) = comp T hs hf fun i => incl h (a i) :=
  toFun_injective (T := T) hs (by
    ext x
    rw [toFun_incl T hs hr, toFun_comp, toFun_comp]
    congr 1
    funext i
    exact congrArg (fun g : C(AddCircle T, ℝ) => g x) (toFun_incl T hs hr h (a i)).symm)

/-- The chain rule at an order above three halves, where functions are differentiable. -/
theorem deriv_comp_of_lt [DecidableEq ι] (hr0 : 1 / 2 < r) (hr1 : 1 / 2 < r - 1)
    (hr1' : |r - 1| ≤ r) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ i : ι, ContDiff ℝ ∞ fun p => fderiv ℝ f p (Pi.single i 1)) (b : ι → Space r) :
    deriv T (comp T hr0 hf b) = ∑ i, mul hr0 hr1' (comp T hr0 (hf' i) b) (deriv T (b i)) := by
  refine coeff_injective (funext fun n => ?_)
  let F : C(AddCircle T, ℂ) := toComplexFun hr0 (comp T hr0 hf b)
  let F' : C(AddCircle T, ℂ) := toComplexFun hr1
    (∑ i, mul hr0 hr1' (comp T hr0 (hf' i) b) (deriv T (b i)))
  have hF : ∀ y : ℝ, HasDerivAt (fun z : ℝ => F z) (F' y) y := fun y => by
    have hb : HasDerivAt (fun z : ℝ => tupleFun (T := T) hr0 b z)
        (fun i => toFun (T := T) hr1 (deriv T (b i)) y) y :=
      hasDerivAt_pi.2 fun i => hasDerivAt_toFun hr1 hr0 (b i) y
    have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hb).ofReal_comp
    refine (hc.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · show _ = F' y
      simp only [F', ← ofReal_toFun, map_sum, ContinuousMap.sum_apply]
      rw [pi_eq_sum_univ' fun i => toFun (T := T) hr1 (deriv T (b i)) y, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toFun_mul hr0 hr1' hr1, ContinuousMap.mul_apply, toFun_comp, map_smul, smul_eq_mul,
        mul_comm]
    · show F z = _
      simp only [F, ← ofReal_toFun, toFun_comp, Function.comp_apply]
  have h := fourierCoeff_of_hasDerivAt F F' hF n
  simp only [F, F', fourierCoeff_toComplexFun] at h
  rw [coeff_deriv, ← h]

/-- **Chain rule.** The derivative of a composition with a smooth function. -/
theorem deriv_comp [DecidableEq ι] (hs : 1 / 2 < s) (h1 : |s - 1| ≤ s) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ i : ι, ContDiff ℝ ∞ fun p => fderiv ℝ f p (Pi.single i 1))
    (a : ι → Space s) :
    deriv T (comp T hs hf a) = ∑ i, mul hs h1 (comp T hs (hf' i) a) (deriv T (a i)) := by
  obtain ⟨r, hsr, hr2⟩ : ∃ r, s ≤ r ∧ (2 : ℝ) ≤ r :=
    ⟨max s 2, le_max_left _ _, le_max_right _ _⟩
  have hr0 : 1 / 2 < r := by linarith
  have hr1 : 1 / 2 < r - 1 := by linarith
  have hr1' : |r - 1| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have key := deriv_comp_of_lt T hr0 hr1 hr1' hf hf'
  have hcl : Continuous fun a : ι → Space s =>
      ∑ i, mul hs h1 (comp T hs (hf' i) a) (deriv T (a i)) :=
    continuous_finsetSum _ fun i _ => by
      have h₁ : Continuous fun a : ι → Space s => mul hs h1 (comp T hs (hf' i) a) :=
        (mul hs h1).continuous.comp (contDiff_comp (T := T) hs (hf' i)).continuous
      exact h₁.clm_apply ((deriv T).continuous.comp (continuous_apply i))
  have hlhs : Continuous fun a : ι → Space s => deriv T (comp T hs hf a) :=
    (deriv T).continuous.comp (contDiff_comp (T := T) hs hf).continuous
  have hlim : Tendsto (fun N => fun i => incl hsr (truncate N (a i) : Space r)) atTop (𝓝 a) :=
    tendsto_pi_nhds.2 fun i => by simpa [incl_truncate] using tendsto_truncate (a i)
  refine tendsto_nhds_unique ((hlhs.tendsto a).comp hlim)
    (((hcl.tendsto a).comp hlim).congr fun N => ?_)
  refine coeff_injective (funext fun n => ?_)
  set b : ι → Space r := fun i => truncate N (a i) with hb
  have hc := congrFun (congrArg coeff (key b)) n
  simp only [Function.comp_apply]
  rw [coeff_deriv, ← incl_comp T hs hr0 hsr, coeff_incl, ← coeff_deriv, hc, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul, coeff_mul, ← incl_comp T hs hr0 hsr]
  exact tsum_congr fun k => by simp [b]

/-- **Leibniz rule.** -/
theorem deriv_mul (hs : 1 / 2 < s) (h : |s| ≤ s) (h1 : |s - 1| ≤ s) (a b : Space s) :
    deriv T (mul hs h a b) = mul hs h1 a (deriv T b) + mul hs h1 b (deriv T a) := by
  classical
  have hf : ContDiff ℝ ∞ fun p : Fin 2 → ℝ => p 0 * p 1 :=
    (contDiff_apply ℝ ℝ 0).mul (contDiff_apply ℝ ℝ 1)
  have hcomp : comp T hs hf ![a, b] = mul hs h a b := toFun_injective (T := T) hs (by
    ext x; simp [toFun_mul hs h hs, tupleFun])
  have hd : ∀ i : Fin 2, comp T hs ((hf.fderiv_right (m := ∞) le_rfl).clm_apply
      (contDiff_const (c := (Pi.single i 1 : Fin 2 → ℝ)))) ![a, b] = ![b, a] i := fun i =>
    toFun_injective (T := T) hs (by
      ext x
      rw [toFun_comp]
      show fderiv ℝ (fun p : Fin 2 → ℝ => p 0 * p 1) _ (Pi.single i 1) = _
      rw [fderiv_fun_mul (differentiable_apply 0 _) (differentiable_apply 1 _),
        (hasFDerivAt_apply (0 : Fin 2) _).fderiv, (hasFDerivAt_apply (1 : Fin 2) _).fderiv]
      fin_cases i <;> simp [tupleFun])
  rw [← hcomp, deriv_comp T hs h1 hf fun i => (hf.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := (Pi.single i 1 : Fin 2 → ℝ))), Fin.sum_univ_two, hd, hd]
  simp [add_comm]

end Products

end Space

end SobolevCircle
