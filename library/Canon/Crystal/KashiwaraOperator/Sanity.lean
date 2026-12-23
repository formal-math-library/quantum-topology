/-
Tests for Kashiwara's operators on Lusztig's algebra `f`.
-/
import Canon.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.KashiwaraOperator

/-!
# Tests for Kashiwara's operators on `U_q^-(𝔤)`

The tests are stated for `f̃_i = kashiwaraF C i` and `ẽ_i = kashiwaraE C i` on Lusztig's
algebra `f`, with `e'_i = LusztigAlgebraB.der C i` and `θ_i^(n)` the divided power at
`q_i = q ^ d i`.
-/

namespace QuantumGroup

namespace KashiwaraOperatorSanity

open LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The string decomposition on which both operators rest: every element of `f` is in exactly
one way a finite sum `∑ n, θ_i^(n) u_n` with `e'_i (u_n) = 0`.  So the value `0` that the
definition keeps for a failing decomposition is never used. -/
theorem string_decomposition (i : I) : Function.Bijective (stringSum C i 0) :=
  stringSum_bijective C i

/-- For `n ≥ 0` the operator `dividedTheta C i n` is left multiplication by the divided power
`θ_i^(n)`. -/
theorem dividedTheta_natCast (i : I) (n : ℕ) (x : LusztigAlgebraB C) :
    dividedTheta C i n x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
        x :=
  LinearMap.congr_fun (Crystal.dividedPowerInt_mulLeft _ (theta C i) n) x

/-- For a negative exponent the operator `dividedTheta C i m` is zero. -/
theorem dividedTheta_of_neg (i : I) (m : ℤ) (h : m < 0) : dividedTheta C i m = 0 :=
  Crystal.dividedPowerInt_of_neg _ _ h

/-- The shift by `d` sends the string element `θ_i^(n) u`, `e'_i (u) = 0`, to `θ_i^(n+d) u`,
read as `0` when `n + d` is negative. -/
theorem stringShift_string (i : I) (d : ℤ) (n : ℕ) (u : LusztigAlgebraB C) (hu : der C i u = 0) :
    stringShift C i d
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
      if 0 ≤ (n : ℤ) + d then
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          ((n : ℤ) + d).toNat * u
      else 0 :=
  stringShift_dividedPower_mul C i d n hu

/-- `f̃_i (θ_i^(n) u) = θ_i^(n+1) u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_string (i : I) (n : ℕ) (u : LusztigAlgebraB C) (hu : der C i u = 0) :
    kashiwaraF C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (n + 1) * u :=
  kashiwaraF_dividedPower_mul C i n hu

/-- `ẽ_i (θ_i^(n+1) u) = θ_i^(n) u` when `e'_i (u) = 0`. -/
theorem kashiwaraE_string_succ (i : I) (n : ℕ) (u : LusztigAlgebraB C) (hu : der C i u = 0) :
    kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
        u :=
  kashiwaraE_dividedPower_succ_mul C i n hu

/-- `ẽ_i u = 0` when `e'_i (u) = 0`: the term with `n = 0` is left out. -/
theorem kashiwaraE_string_zero (i : I) (u : LusztigAlgebraB C) (hu : der C i u = 0) :
    kashiwaraE C i u = 0 :=
  kashiwaraE_apply_of_der_eq_zero C i hu

/-- `f̃_i` is the only linear operator with the values `f̃_i (θ_i^(n) u) = θ_i^(n+1) u`. -/
theorem kashiwaraF_unique (i : I) (T : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hT : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) :
    T = kashiwaraF C i :=
  eq_kashiwaraF C i T hT

/-- `ẽ_i` is the only linear operator with the values `ẽ_i (u) = 0` and
`ẽ_i (θ_i^(n+1) u) = θ_i^(n) u`. -/
theorem kashiwaraE_unique (i : I) (T : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hT0 : ∀ u : LusztigAlgebraB C, der C i u = 0 → T u = 0)
    (hT : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) :
    T = kashiwaraE C i :=
  eq_kashiwaraE C i T hT0 hT

/-- `ẽ_i f̃_i = 1` on `f`. -/
theorem kashiwaraE_kashiwaraF (i : I) (x : LusztigAlgebraB C) :
    kashiwaraE C i (kashiwaraF C i x) = x :=
  kashiwaraE_kashiwaraF_apply C i x

/-- `f̃_i` is injective on `f`. -/
theorem kashiwaraF_inj (i : I) : Function.Injective (kashiwaraF C i) :=
  kashiwaraF_injective C i

/-- `ẽ_i x = 0` exactly when `e'_i (x) = 0`. -/
theorem kashiwaraE_eq_zero_iff_der (i : I) (x : LusztigAlgebraB C) :
    kashiwaraE C i x = 0 ↔ der C i x = 0 :=
  kashiwaraE_eq_zero_iff C i x

/-- `f̃_i ẽ_i` fixes `θ_i^(n+1) u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_kashiwaraE_string_succ (i : I) (n : ℕ) (u : LusztigAlgebraB C)
    (hu : der C i u = 0) :
    kashiwaraF C i (kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (n + 1) * u :=
  kashiwaraF_kashiwaraE_dividedPower_succ_mul C i n hu

/-- `x - f̃_i ẽ_i x` is killed by `e'_i`. -/
theorem der_sub_kashiwaraF_kashiwaraE_eq_zero (i : I) (x : LusztigAlgebraB C) :
    der C i (x - kashiwaraF C i (kashiwaraE C i x)) = 0 :=
  der_sub_kashiwaraF_kashiwaraE C i x

/-- `ẽ_i 1 = 0`. -/
theorem kashiwaraE_one (i : I) : kashiwaraE C i 1 = 0 :=
  LusztigAlgebraB.kashiwaraE_one C i

/-- `f̃_i 1 = θ_i`. -/
theorem kashiwaraF_one (i : I) : kashiwaraF C i 1 = theta C i :=
  LusztigAlgebraB.kashiwaraF_one C i

/-- `f̃_i^n 1 = θ_i^(n)`: the string of `1`. -/
theorem kashiwaraF_pow_one (i : I) (n : ℕ) :
    (kashiwaraF C i ^ n) 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n :=
  LusztigAlgebraB.kashiwaraF_pow_one C i n

/-- `ẽ_i θ_i^(n+1) = θ_i^(n)`. -/
theorem kashiwaraE_dividedPower_succ (i : I) (n : ℕ) :
    kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n :=
  LusztigAlgebraB.kashiwaraE_dividedPower_succ C i n

/-- `ẽ_i θ_i = 1`. -/
theorem kashiwaraE_theta (i : I) : kashiwaraE C i (theta C i) = 1 :=
  LusztigAlgebraB.kashiwaraE_theta C i

/-- `f̃_i θ_i = θ_i² / (q_i + q_i⁻¹)`, the second divided power. -/
theorem kashiwaraF_theta (i : I) :
    kashiwaraF C i (theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        theta C i ^ 2 := by
  rw [LusztigAlgebraB.kashiwaraF_theta, dividedPower_two, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `f̃_i θ_j = θ_i θ_j` for `j ≠ i`. -/
theorem kashiwaraF_theta_of_ne (i j : I) (h : j ≠ i) :
    kashiwaraF C i (theta C j) = theta C i * theta C j :=
  LusztigAlgebraB.kashiwaraF_theta_of_ne C h

/-- `ẽ_i θ_j = 0` for `j ≠ i`. -/
theorem kashiwaraE_theta_of_ne (i j : I) (h : j ≠ i) : kashiwaraE C i (theta C j) = 0 :=
  LusztigAlgebraB.kashiwaraE_theta_of_ne C h

/-- `ẽ_i (θ_i θ_j) = θ_j` for `j ≠ i`. -/
theorem kashiwaraE_theta_mul_theta_of_ne (i j : I) (h : j ≠ i) :
    kashiwaraE C i (theta C i * theta C j) = theta C j :=
  LusztigAlgebraB.kashiwaraE_theta_mul_theta_of_ne C h

/-- `ẽ_i (θ_j θ_i) = q^(-i·j) θ_j` for `j ≠ i`: here the string decomposition is not the
monomial itself. -/
theorem kashiwaraE_theta_mul_theta_of_ne' (i j : I) (h : j ≠ i) :
    kashiwaraE C i (theta C j * theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j :=
  LusztigAlgebraB.kashiwaraE_theta_mul_theta_of_ne' C h

/-- `ẽ_i (θ_i²) = (q_i + q_i⁻¹) θ_i`. -/
theorem kashiwaraE_theta_sq (i : I) :
    kashiwaraE C i (theta C i ^ 2) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) • theta C i := by
  rw [LusztigAlgebraB.kashiwaraE_theta_sq, qInt_two, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `ẽ_i` is not the skew derivation `e'_i`. -/
theorem kashiwaraE_ne_der (i : I) : kashiwaraE C i ≠ der C i :=
  LusztigAlgebraB.kashiwaraE_ne_der C i

/-- `f̃_i` is not left multiplication by `θ_i`. -/
theorem kashiwaraF_ne_mulLeft (i : I) :
    kashiwaraF C i ≠ LinearMap.mulLeft (RatFunc ℚ) (theta C i) :=
  LusztigAlgebraB.kashiwaraF_ne_mulLeft C i

/-- `f̃_i` raises the weight by `i`: it maps `f_ν` into `f_(ν+i)`. -/
theorem kashiwaraF_weight (i : I) (ν : I →₀ ℕ) (x : LusztigAlgebraB C)
    (hx : x ∈ weightSpace C ν) : kashiwaraF C i x ∈ weightSpace C (ν + Finsupp.single i 1) :=
  kashiwaraF_mem_weightSpace C i hx

/-- `ẽ_i` lowers the weight by `i`: it maps `f_(ν+i)` into `f_ν`. -/
theorem kashiwaraE_weight (i : I) (ν : I →₀ ℕ) (x : LusztigAlgebraB C)
    (hx : x ∈ weightSpace C (ν + Finsupp.single i 1)) : kashiwaraE C i x ∈ weightSpace C ν :=
  kashiwaraE_mem_weightSpace C i hx

/-- `ẽ_i` kills the weight space `f_ν` when `i` does not occur in `ν`. -/
theorem kashiwaraE_weight_zero (i : I) (ν : I →₀ ℕ) (x : LusztigAlgebraB C)
    (hx : x ∈ weightSpace C ν) (hν : ν i = 0) : kashiwaraE C i x = 0 :=
  kashiwaraE_eq_zero_of_mem_weightSpace C i hx hν

/-- In rank one (type `A₁`, the quantum group of `𝔰𝔩₂`) the string of `1` consists of the
divided powers of the generator at `q`. -/
theorem typeA_one_kashiwaraF_pow_one (n : ℕ) :
    (kashiwaraF (CartanDatum.typeA 1) 0 ^ n) 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (theta (CartanDatum.typeA 1) 0) n := by
  have h := LusztigAlgebraB.kashiwaraF_pow_one (CartanDatum.typeA 1) 0 n
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rwa [hd, pow_one] at h

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`): `ẽ_0 (θ_1 θ_0) = q θ_1`. -/
theorem typeA_two_kashiwaraE_theta_mul_theta :
    kashiwaraE (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 := by
  have h := LusztigAlgebraB.kashiwaraE_theta_mul_theta_of_ne' (CartanDatum.typeA 2)
    (i := 0) (j := 1) (by decide)
  rwa [typeA_two_pairing_zero_one, neg_neg, zpow_one] at h

/-- In type `A₂`: `f̃_0 (θ_1 θ_0) = θ_0 θ_1 θ_0 - (q - q / (q + q⁻¹)) θ_0² θ_1`, which is not
`θ_0 θ_1 θ_0`. -/
theorem typeA_two_kashiwaraF_theta_mul_theta :
    kashiwaraF (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 -
        ((RatFunc.X : RatFunc ℚ) - RatFunc.X * (RatFunc.X + RatFunc.X⁻¹)⁻¹) •
          (theta (CartanDatum.typeA 2) 0 ^ 2 * theta (CartanDatum.typeA 2) 1) := by
  have h := LusztigAlgebraB.kashiwaraF_theta_mul_theta_of_ne' (CartanDatum.typeA 2)
    (i := 0) (j := 1) (by decide)
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [typeA_two_pairing_zero_one, neg_neg, zpow_one, hd, pow_one, dividedPower_two,
    Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [h, mul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, sub_smul, ← mul_assoc, ← mul_assoc,
    ← sq]
  abel

/-- In type `A₂` the operators `f̃_0` and `f̃_1` do not commute: `f̃_0 f̃_1 1 ≠ f̃_1 f̃_0 1`. -/
theorem typeA_two_kashiwaraF_not_comm :
    kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 1 1) ≠
      kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1) :=
  LusztigAlgebraB.kashiwaraF_kashiwaraF_one_ne (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
    (by rw [typeA_two_pairing_zero_one]; decide)

end KashiwaraOperatorSanity

end QuantumGroup
