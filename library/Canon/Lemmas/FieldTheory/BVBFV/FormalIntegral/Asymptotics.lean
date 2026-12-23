/-
The formal expectation value is the asymptotic expansion of an oscillatory integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.StationaryPhase

/-!
# The expectation value as an asymptotic expansion

The expectation value of the Taylor series of a Schwartz function `g` is the asymptotic expansion of
the integral of `exp (i Q / ħ) g`, divided by the Gaussian integral.  With values in the Laurent
series in the root of `ħ` the terms of the stationary phase series are monomials, and their sum has
the same coefficients.

## Main definitions

* `taylor g`: the Taylor coefficients of `g` at the origin.

## Main results

* `isBigO_expectationValue`: the expectation value is an asymptotic expansion.
* `phaseTerm_algebraMap`: the terms of the stationary phase series in the Laurent series.
* `sum_coeff_of_hasSum_single`: the coefficients of a sum of monomials.
-/

open Module Matrix MeasureTheory Filter Topology Asymptotics
open BVBFV Supplements.StationaryPhase
open scoped SchwartzMap LineDeriv

noncomputable section

namespace Supplements.FibreIntegral

section Line

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}}

/-- The vector of a point with respect to the coordinates on the lines, zero for a parameter. -/
def lineVector : (W.prod (lineSpace deg)).Point → EuclideanSpace ℝ (Fin m)
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr r, t⟩ => EuclideanSpace.single r (show ℝ from t)

/-- The Taylor coefficients at the origin of a function of the coordinates on the lines. -/
def taylor (g : EuclideanSpace ℝ (Fin m) → ℂ) (l : List (W.prod (lineSpace deg)).Point) : ℂ :=
  iteratedFDeriv ℝ l.length g 0 fun i => lineVector (l.get i)

/-- Contractions of Taylor coefficients are those of derivatives. -/
theorem iterate_wickContraction_taylor (q : Matrix (Fin m) (Fin m) ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (k : ℕ) (l : List (W.prod (lineSpace deg)).Point) :
    (wickContraction deg q W)^[k] (taylor g) l =
      (quadraticDerivative q⁻¹ ^ k) (∂^{fun i => lineVector (l.get i)} g) 0 := by
  induction k generalizing l with
  | zero => exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', wickContraction, pow_succ, Module.End.mul_apply]
    rw [show quadraticDerivative q⁻¹ (∂^{fun i => lineVector (l.get i)} g) = ∑ r, ∑ s, q⁻¹ r s •
      ∂^{fun i => lineVector ((⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr s, (1 : ℝ)⟩ :: l :
        List (W.prod (lineSpace deg)).Point).get i)} g from rfl]
    simp only [ih, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]

/-- **The expectation value of a Schwartz function** in terms of its derivatives. -/
theorem coeff_expectationValue_taylor (q : GL (Fin m) ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (k : ℕ) : (expectationValue deg q W (taylor g) []).coeff k = (Complex.I / 2) ^ k /
      (k.factorial : ℂ) * (quadraticDerivative (q : Matrix (Fin m) (Fin m) ℝ)⁻¹ ^ k) g 0 := by
  rw [expectationValue, PowerSeries.coeff_mk, List.map_nil, iterate_wickContraction_taylor]
  rfl

/-- **The Gaussian integral over lines of even degree** is the oscillatory integral. -/
theorem tendsto_gaussianIntegral (hdeg : ∀ r, Even (deg r)) {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : q.IsSymm) (hdet : q.det ≠ 0) {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => ∫ x : Fin m → ℝ,
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ) - ε * (x ⬝ᵥ x : ℝ))) (𝓝[>] 0)
      (𝓝 (gaussianIntegral deg q ħ)) := by
  set σ : {r // Even (deg r)} ≃ Fin m := Equiv.subtypeUnivEquiv hdeg
  have h1 : q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r => r.1) = q.submatrix σ σ := rfl
  have : IsEmpty {r // Odd (deg r)} := ⟨fun r => Int.not_even_iff_odd.2 r.2 (hdeg r.1)⟩
  rw [gaussianIntegral_eq hħ (hq.submatrix _) (by rwa [h1, det_submatrix_equiv_self]),
    gaussianNormalisation, h1, BVBFV.signature_submatrix_equiv, det_submatrix_equiv_self,
    Fintype.card_congr σ]
  simpa using tendsto_integral_exp_quadratic hq hdet hħ

/-- **The expectation value is the asymptotic expansion** of the normalised integral of a Schwartz
function against the weight `exp (i xᵀqx / 2ħ)`. -/
theorem isBigO_expectationValue (hdeg : ∀ r, Even (deg r)) (q : GL (Fin m) ℝ)
    (hq : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm) (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (n : ℕ) :
    (fun ħ : ℝ => (∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (Complex.I / (2 * ħ) *
        (x ⬝ᵥ (q : Matrix (Fin m) (Fin m) ℝ) *ᵥ x : ℝ)) * g x) - gaussianIntegral deg q ħ *
          ∑ k ∈ Finset.range n, (ħ : ℂ) ^ k * (expectationValue deg q W (taylor g) []).coeff k)
      =O[𝓝[>] 0] fun ħ : ℝ => gaussianIntegral deg q ħ * (ħ : ℂ) ^ n := by
  refine IsBigO.of_bound ((1 + Real.exp 1) * (∫ ξ, ‖(FourierTransform.fourierInv
    ((quadraticDerivative (q : Matrix (Fin m) (Fin m) ℝ)⁻¹ ^ n) g) :
      𝓢(EuclideanSpace ℝ (Fin m), ℂ)) ξ‖) * (1 / 2) ^ n) ?_
  filter_upwards [self_mem_nhdsWithin] with ħ (hħ : 0 < ħ)
  have h := norm_integral_exp_quadratic_mul_sub_le (isHermitian_iff_isSymm.2 hq) q.det_ne_zero hħ
    (tendsto_gaussianIntegral hdeg hq q.det_ne_zero hħ) g n
  simp only [coeff_expectationValue_taylor, mul_left_comm ((ħ : ℂ) ^ _)]
  simp only [← mul_assoc] at h ⊢
  refine h.trans_eq ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hħ.le, div_eq_mul_one_div ħ,
    mul_pow]
  ring

end Line

section LaurentSeries

/-- The coefficients of the sum of a series of Laurent series. -/
theorem hasSum_coeff {f : ℕ → LaurentSeries ℂ} {a : LaurentSeries ℂ} (h : HasSum f a) (n : ℤ) :
    HasSum (fun k => (f k).coeff n) (a.coeff n) :=
  h.map (AddMonoidHom.mk' (fun x : LaurentSeries ℂ => x.coeff n) fun _ _ => HahnSeries.coeff_add)
    (LaurentSeries.uniformContinuous_coeff n).continuous

/-- The coefficients of a sum of monomials of growing orders. -/
theorem sum_coeff_of_hasSum_single {m : ℕ} {c : ℕ → ℂ} {a : LaurentSeries ℂ}
    (h : HasSum (fun k : ℕ => (HahnSeries.single (2 * k + m : ℤ) (c k) : LaurentSeries ℂ)) a)
    (K : ℕ) (t : ℂ) : ∑ n ∈ Finset.range (m + 2 * K), a.coeff n * t ^ n =
      t ^ m * ∑ k ∈ Finset.range K, c k * (t ^ 2) ^ k := by
  have h1 (n : ℕ) (hn : n ∈ Finset.range (m + 2 * K)) : a.coeff n * t ^ n =
      ∑ k ∈ Finset.range K, if n = m + 2 * k then c k * t ^ n else 0 := by
    have h2 := hasSum_coeff h n
    have h3 : ∀ k ∉ Finset.range K,
        (HahnSeries.single (2 * k + m : ℤ) (c k) : LaurentSeries ℂ).coeff n = 0 := fun k hk => by
      rw [Finset.mem_range] at hn hk
      exact HahnSeries.coeff_single_of_ne (by omega)
    rw [h2.unique (hasSum_sum_of_ne_finset_zero h3), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne n (m + 2 * k) with hk | hk
    · rw [if_pos hk, show (n : ℤ) = 2 * k + m by omega, HahnSeries.coeff_single_same]
    · rw [if_neg hk, HahnSeries.coeff_single_of_ne (by omega), zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))]
  ring

/-- The expectation value of a complex function with values in a larger field. -/
theorem coeff_expectationValue_algebraMap {K : Type*} [Field K] [Algebra ℂ K] {m : ℕ}
    {deg : Fin m → ℤ} {W : GradedSpace.{0}} (q : GL (Fin m) ℝ)
    (h : List (W.prod (lineSpace deg)).Point → ℂ) (l : List W.Point) (k : ℕ) :
    (expectationValue deg q W (fun l => algebraMap ℂ K (h l)) l).coeff k =
      algebraMap ℂ K ((expectationValue deg q W h l).coeff k) := by
  have h1 : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k]
      (fun l => algebraMap ℂ K (h l)) = fun l => algebraMap ℂ K
        ((wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] h l) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext l
      simp only [wickContraction, map_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
        (map_smul ((Algebra.linearMap ℂ K).restrictScalars ℝ) _ _).symm
  rw [expectationValue, expectationValue, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h1]
  exact ((Algebra.linearMap ℂ K).map_smul _ _).symm

/-- The terms of the stationary phase series of a complex function in the Laurent series. -/
theorem phaseTerm_algebraMap {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}} (q : GL (Fin m) ℝ)
    (h : List (W.prod (lineSpace deg)).Point → ℂ) (l : List W.Point) (k : ℕ) :
    phaseTerm deg q (HahnSeries.single 1 1 : LaurentSeries ℂ)
      (fun l => algebraMap ℂ (LaurentSeries ℂ) (h l)) l k =
        HahnSeries.single (2 * k + ∑ r, ((deg r).negOnePow : ℤ))
          (gaussianIntegral deg q 1 * (expectationValue deg q W h l).coeff k) := by
  rw [phaseTerm, coeff_expectationValue_algebraMap, Algebra.smul_def,
    LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply, ← RatFunc.single_zpow,
    HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, add_zero, zero_add, one_mul]

/-- A shorter sum has an error of its order. -/
theorem isBigO_sub_sum_of_le {f : ℝ → ℂ} {a : ℕ → ℂ} {N N' : ℕ} (hN : N ≤ N')
    (h : (fun t => f t - ∑ n ∈ Finset.range N', a n * (√t : ℂ) ^ n) =O[𝓝[>] 0] fun t => √t ^ N') :
    (fun t => f t - ∑ n ∈ Finset.range N, a n * (√t : ℂ) ^ n) =O[𝓝[>] 0] fun t => √t ^ N := by
  have hle {n : ℕ} (hn : N ≤ n) : (fun t : ℝ => √t ^ n) =O[𝓝[>] 0] fun t => √t ^ N := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    rw [one_mul, norm_pow, norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg t) (Real.sqrt_le_one.2 ht.2.le) hn
  have h1 (t : ℝ) : f t - ∑ n ∈ Finset.range N, a n * (√t : ℂ) ^ n =
      f t - ∑ n ∈ Finset.range N', a n * (√t : ℂ) ^ n +
        ∑ n ∈ Finset.Ico N N', a n * (√t : ℂ) ^ n := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    ring
  simp only [h1]
  refine (h.trans (hle hN)).add (IsBigO.fun_sum fun n hn => ?_)
  refine IsBigO.trans (IsBigO.of_bound ‖a n‖ (Eventually.of_forall fun t => ?_))
    (hle (Finset.mem_Ico.1 hn).1)
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real]

end LaurentSeries

end Supplements.FibreIntegral
