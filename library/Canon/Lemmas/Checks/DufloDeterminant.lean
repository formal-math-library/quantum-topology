/-
The square root of the Duflo function is a square root of the determinant.
-/
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Duflo.SinhSeries
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.SkeinStructure.LoopExpansion.TraceLog
import Mathlib.Algebra.CharZero.Infinite

/-!
# The determinant formula for `j^(1/2)`

For a finite-dimensional Lie algebra `g` in characteristic zero, `j^(1/2)` is the power series on
`g` with constant term one whose square is `det (sinh (ad x / 2) / (ad x / 2))`.  The library
defines `LieSuper.dufloSqrt` by traces and modified Bernoulli numbers; here the formula with the
determinant is proved, and shown to characterize the series.

* `Checks.DufloDeterminant.alongLine`: a power series on `g` along the line through `x`.
* `Checks.DufloDeterminant.atMatrix`: the value `f (t A)` of a power series `f` at a matrix.
* `Checks.DufloDeterminant.eq_dufloSqrt_iff`: the characterization.
-/

namespace Checks.DufloDeterminant

open PowerSeries LieSuper LieSuper.UniversalEnveloping Finset

variable {k : Type*} [Field k]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `f (t A)` of power series in `t`. -/
noncomputable def atMatrix (f : k⟦X⟧) (A : Matrix ι ι k) : Matrix ι ι k⟦X⟧ :=
  Matrix.of fun i j => mk fun n => coeff n f * (A ^ n) i j

/-- The value of the constant series one. -/
theorem atMatrix_one (A : Matrix ι ι k) : atMatrix 1 A = 1 := by
  ext i j n
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases hij : i = j <;> simp [atMatrix, Matrix.one_apply, hij]
  · by_cases hij : i = j <;> simp [atMatrix, Matrix.one_apply, hij, coeff_one, hn]

/-- The value of a product of series. -/
theorem atMatrix_mul (f h : k⟦X⟧) (A : Matrix ι ι k) :
    atMatrix (f * h) A = atMatrix f A * atMatrix h A := by
  ext i j n
  simp only [atMatrix, Matrix.of_apply, coeff_mk, Matrix.mul_apply, map_sum, coeff_mul]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, pow_add, Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun l _ => by ring

/-- The value of a power of a series. -/
theorem atMatrix_pow (f : k⟦X⟧) (A : Matrix ι ι k) (n : ℕ) :
    atMatrix (f ^ n) A = atMatrix f A ^ n := by
  induction n with
  | zero => simp [atMatrix_one]
  | succ n ih => rw [pow_succ, pow_succ, atMatrix_mul, ih]

/-- The value of a series, with its constant part one split off. -/
theorem one_add_atMatrix (f : k⟦X⟧) (A : Matrix ι ι k) : 1 + atMatrix (f - 1) A = atMatrix f A := by
  rw [← atMatrix_one A]
  ext i j n
  simp only [atMatrix, Matrix.of_apply, Matrix.add_apply, coeff_mk, map_sub, map_add]
  ring

/-- The coefficients of the trace of a value. -/
theorem coeff_trace_atMatrix (f : k⟦X⟧) (A : Matrix ι ι k) (n : ℕ) :
    coeff n (atMatrix f A).trace = coeff n f * (A ^ n).trace := by
  simp [Matrix.trace, atMatrix, mul_sum]

end Matrix

variable [CharZero k] {L : Type*} [AddCommGroup L] [Module k L] {g : LieSuperalgebraB k L}

/-- The power series `t ↦ F (t x)`, for a power series `F` on `g` given as a functional on
`S(g)`. -/
noncomputable def alongLine (F : SuperSymmetricAlgebra g →ₗ[k] k) (x : L) : k⟦X⟧ :=
  mk fun n => F (SuperSymmetricAlgebra.ι g x ^ n) / n.factorial

/-- The product of power series, along a line. -/
theorem alongLine_convolve {x : L} (hx : x ∈ g.part 0) (F G : SuperSymmetricAlgebra g →ₗ[k] k) :
    alongLine (convolve (LieSuperalgebraB.abelian g.part g.isCompl) F G) x =
      alongLine F x * alongLine G x := by
  ext n
  have h := convolve_ι_pow (g := LieSuperalgebraB.abelian g.part g.isCompl) F G (x := x) hx n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, alongLine, coeff_mk]
  refine (congrArg (· / (n.factorial : k)) h).trans ?_
  simp only [alongLine, coeff_mk, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h0 : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [nsmul_eq_mul, Nat.cast_choose k hm']
  change _ * (F (SuperSymmetricAlgebra.ι g x ^ m) *
    G (SuperSymmetricAlgebra.ι g x ^ (n - m))) / _ = _
  field_simp

/-- The powers of a power series, along a line. -/
theorem alongLine_convPow {x : L} (hx : x ∈ g.part 0) (F : SuperSymmetricAlgebra g →ₗ[k] k)
    (m : ℕ) : alongLine (convPow (LieSuperalgebraB.abelian g.part g.isCompl) F m) x =
      alongLine F x ^ m := by
  induction m with
  | zero =>
    ext n
    rcases n with _ | n
    · have h := convPow_zero_one (g := LieSuperalgebraB.abelian g.part g.isCompl) (f := F)
      rw [alongLine, coeff_mk, pow_zero, pow_zero, coeff_zero_one]
      refine (congrArg (· / (Nat.factorial 0 : k)) h).trans (by simp)
    · have h := convPow_zero_ι_pow (g := LieSuperalgebraB.abelian g.part g.isCompl) F x n
      rw [alongLine, coeff_mk, pow_zero, coeff_one, if_neg n.succ_ne_zero]
      refine (congrArg (· / (Nat.factorial (n + 1) : k)) h).trans (by simp)
  | succ m ih => rw [convPow_succ, alongLine_convolve hx, ih, pow_succ']

/-- The logarithm of `j^(1/2)` along a line. -/
theorem alongLine_dufloLog {x : L} (hx : x ∈ g.part 0) :
    alongLine (dufloLog g) x =
      mk fun n => (modifiedBernoulli n : k) * g.supertrace (g.bracket x ^ n) := by
  ext n
  have h0 : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [alongLine, coeff_mk, coeff_mk, dufloLog_ι_pow hx]
  field_simp

/-- Along a line `j^(1/2)` is the exponential of its logarithm. -/
theorem alongLine_dufloSqrt [FiniteDimensional k L] {x : L} (hx : x ∈ g.part 0) :
    alongLine (dufloSqrt g) x = (exp k).subst (alongLine (dufloLog g) x) := by
  have h0 : constantCoeff (alongLine (dufloLog g) x) = 0 := by
    rw [alongLine_dufloLog hx, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      modifiedBernoulli_zero, Rat.cast_zero, zero_mul]
  ext n
  rw [coeff_exp_subst h0, alongLine, coeff_mk, dufloSqrt_ι_pow, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← alongLine_convPow hx, mul_div_assoc, alongLine, coeff_mk]

/-- On a purely even `g` a functional on `S(g)` that vanishes on the powers of the elements of `g`
is zero. -/
theorem eq_zero_of_ι_pow (h : ∀ y : L, y ∈ g.part 0) {F : SuperSymmetricAlgebra g →ₗ[k] k}
    (hF : ∀ (x : L) (n : ℕ), F (SuperSymmetricAlgebra.ι g x ^ n) = 0) : F = 0 := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.zero_apply]
  induction u using UniversalEnveloping.induction_left generalizing F with
  | one => simpa using hF 0 0
  | add u v hu hv => rw [map_add, hu hF, hv hF, add_zero]
  | smul r u hu => rw [map_smul, hu hF, smul_zero]
  | ι_mul y u hu =>
    refine hu (F := F ∘ₗ LinearMap.mulLeft k (SuperSymmetricAlgebra.ι g y)) fun x n => ?_
    set P : Polynomial k := ∑ m ∈ range (n + 1 + 1), Polynomial.monomial m
      (F (SuperSymmetricAlgebra.ι g y ^ m * SuperSymmetricAlgebra.ι g x ^ (n + 1 - m)) *
        (n + 1).choose m) with hP
    have h0 : P = 0 := Polynomial.funext fun c => by
      have h1 := hF (c • y + x) (n + 1)
      have hc : Commute (SuperSymmetricAlgebra.ι g (c • y)) (SuperSymmetricAlgebra.ι g x) :=
        SuperSymmetricAlgebra.mul_comm_of_even h _ _
      rw [map_add, hc.add_pow, map_sum] at h1
      rw [hP, Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h1]
      refine sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval_monomial, map_smul, smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul,
        ← nsmul_eq_mul' (SuperSymmetricAlgebra.ι g y ^ m * _), map_nsmul, nsmul_eq_mul, smul_eq_mul]
      ring
    have h1 := congrArg (Polynomial.coeff · 1) h0
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero]
      at h1
    rw [sum_ite_eq' (range (n + 1 + 1)) 1, if_pos (mem_range.2 (by omega)), pow_one,
      Nat.choose_one_right, Nat.add_sub_cancel] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_ne_zero.2 n.succ_ne_zero)

variable [FiniteDimensional k L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The determinant formula.**  For a Lie algebra `g` the square of `j^(1/2)` is
`det (sinh (ad x / 2) / (ad x / 2))`, along every line. -/
theorem alongLine_dufloSqrt_sq (h : ∀ y : L, y ∈ g.part 0) (b : Module.Basis ι k L) {s : k⟦X⟧}
    (hs : X * s = rescale (1 / 2) (exp k) - rescale (-(1 / 2)) (exp k)) (x : L) :
    alongLine (dufloSqrt g) x ^ 2 = (atMatrix s (LinearMap.toMatrix b b (g.bracket x))).det := by
  have hs' : s = map (algebraMap ℚ k) sinhHalfDivHalf := by
    refine mul_left_cancel₀ X_ne_zero (hs.trans ?_)
    have h1 := congrArg (map (algebraMap ℚ k)) X_mul_sinhHalfDivHalf
    rw [map_mul, map_X] at h1
    rw [h1]
    ext n
    simp [coeff_rescale, coeff_exp]
  have h0 : constantCoeff (alongLine (dufloLog g) x) = 0 := by
    rw [alongLine_dufloLog (h x), ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      modifiedBernoulli_zero, Rat.cast_zero, zero_mul]
  rw [alongLine_dufloSqrt (h x), pow_two, ← KnotsQuivers.exp_subst_add h0 h0, ← one_add_atMatrix]
  refine SkeinStructure.LoopExpansion.exp_subst_eq_det_one_add (fun i j => ?_) fun d => ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, atMatrix, Matrix.of_apply, coeff_mk, hs', map_sub,
      coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_sinhHalfDivHalf, map_one,
      coeff_zero_one, sub_self, zero_mul]
  · rw [alongLine_dufloLog (h x), map_add, coeff_mk, supertrace_eq_trace_of_even _ _ h,
      LinearMap.trace_eq_matrix_trace k b, ← LinearMap.toMatrix_pow]
    simp_rw [← atMatrix_pow, coeff_trace_atMatrix, ← mul_assoc]
    rw [← sum_mul, ← add_mul]
    congr 1
    have h1 : modifiedBernoulli d + modifiedBernoulli d = ∑ j ∈ range d,
        (-1) ^ j / ((j : ℚ) + 1) * coeff d ((sinhHalfDivHalf - 1) ^ (j + 1)) := by
      rw [modifiedBernoulli, coeff_smul, ← two_mul, smul_eq_mul, ← mul_assoc,
        mul_one_div_cancel two_ne_zero, one_mul, map_sum, ← Ico_add_one_right_eq_Icc,
        sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_smul, smul_eq_mul, add_comm 1 j, pow_add (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j]
      push_cast
      ring
    rw [← Rat.cast_add, h1, Rat.cast_sum, hs']
    refine sum_congr rfl fun j _ => ?_
    rw [← map_one (map (algebraMap ℚ k)), ← map_sub, ← map_pow, coeff_map]
    push_cast
    rfl

/-- **The characterization.**  For a Lie algebra `g` the series `j^(1/2)` is the only power series
on `g` with constant term one whose square is `det (sinh (ad x / 2) / (ad x / 2))`. -/
theorem eq_dufloSqrt_iff (h : ∀ y : L, y ∈ g.part 0) (b : Module.Basis ι k L) {s : k⟦X⟧}
    (hs : X * s = rescale (1 / 2) (exp k) - rescale (-(1 / 2)) (exp k))
    (F : SuperSymmetricAlgebra g →ₗ[k] k) :
    F = dufloSqrt g ↔ F 1 = 1 ∧ ∀ x,
      alongLine F x ^ 2 = (atMatrix s (LinearMap.toMatrix b b (g.bracket x))).det := by
  refine ⟨?_, fun ⟨h1, h2⟩ => sub_eq_zero.1 (eq_zero_of_ι_pow h fun x n => ?_)⟩
  · rintro rfl
    exact ⟨dufloSqrt_one g, alongLine_dufloSqrt_sq h b hs⟩
  · have h0 : ∀ G : SuperSymmetricAlgebra g →ₗ[k] k, G 1 = 1 → coeff 0 (alongLine G x) = 1 :=
      fun G hG => by simp [alongLine, hG]
    have h3 : alongLine F x = alongLine (dufloSqrt g) x := by
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 ((h2 x).trans
        (alongLine_dufloSqrt_sq h b hs x).symm)).resolve_right fun h4 => ?_
      have h5 := congrArg (coeff 0) h4
      rw [map_neg, h0 F h1, h0 _ (dufloSqrt_one g)] at h5
      norm_num at h5
    have h4 := congrArg (coeff n) h3
    rw [alongLine, alongLine, coeff_mk, coeff_mk,
      div_left_inj' (Nat.cast_ne_zero.2 n.factorial_ne_zero)] at h4
    rw [LinearMap.sub_apply, h4, sub_self]

end Checks.DufloDeterminant
