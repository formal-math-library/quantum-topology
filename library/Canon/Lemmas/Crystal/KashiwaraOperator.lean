/-
Kashiwara's operators on Lusztig's algebra `f`: rules, values, weights.
-/
import Canon.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# Kashiwara's operators on `f`

Rules for computing `ẽ_i` and `f̃_i` on Lusztig's algebra `f` from the string decomposition
along `θ_i`, their values on small elements, and their effect on the weight spaces.
-/

section

/-!
## Rules for Kashiwara's operators on `f`

The values of `f̃_i = kashiwaraF C i` and `ẽ_i = kashiwaraE C i` on the strings `θ_i^(n) u`,
`e'_i (u) = 0`, and what follows from them: both operators are determined by these values,
`ẽ_i f̃_i = 1`, `f̃_i` is injective, the kernel of `ẽ_i` is the kernel of `e'_i`, and `f̃_i ẽ_i`
is the projection that removes the component of string length zero.

Here `θ_i^(n)` is `dividedPowerB (q ^ d i) (theta C i) n`, with `q` the unit `RatFunc.X` of `ℚ(q)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `f̃_i (θ_i^(n) u) = θ_i^(n+1) u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_dividedPower_mul (i : I) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    kashiwaraF C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (n + 1) * u := by
  have h := stringShift_dividedPower_mul C i 1 n hu
  rw [if_pos (by positivity)] at h
  exact h

/-- `ẽ_i (θ_i^(n+1) u) = θ_i^(n) u` when `e'_i (u) = 0`. -/
theorem kashiwaraE_dividedPower_succ_mul (i : I) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
        u := by
  have h := stringShift_dividedPower_mul C i (-1) (n + 1) hu
  rw [if_pos (by push_cast; omega)] at h
  have e : (((n + 1 : ℕ) : ℤ) + -1).toNat = n := by push_cast; omega
  rw [e] at h
  exact h

/-- `ẽ_i u = 0` when `e'_i (u) = 0`. -/
theorem kashiwaraE_apply_of_der_eq_zero (i : I) {u : LusztigAlgebraB C} (hu : der C i u = 0) :
    kashiwaraE C i u = 0 := by
  have h := stringShift_dividedPower_mul C i (-1) 0 hu
  rw [if_neg (by simp), dividedPower_zero, one_mul] at h
  exact h

/-- The divided power `θ_i^(0)` is `1`. -/
theorem dividedPower_theta_zero (i : I) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) 0 =
      1 :=
  dividedPower_zero _ _

/-- The divided power `θ_i^(1)` is `θ_i`. -/
theorem dividedPower_theta_one (i : I) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) 1 =
      theta C i :=
  dividedPower_one _ _

/-- `f̃_i u = θ_i u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_apply_of_der_eq_zero (i : I) {u : LusztigAlgebraB C} (hu : der C i u = 0) :
    kashiwaraF C i u = theta C i * u := by
  have h := kashiwaraF_dividedPower_mul C i 0 hu
  rwa [dividedPower_theta_zero, one_mul, zero_add, dividedPower_theta_one] at h

/-- `ẽ_i (θ_i u) = u` when `e'_i (u) = 0`. -/
theorem kashiwaraE_theta_mul (i : I) {u : LusztigAlgebraB C} (hu : der C i u = 0) :
    kashiwaraE C i (theta C i * u) = u := by
  have h := kashiwaraE_dividedPower_succ_mul C i 0 hu
  rwa [dividedPower_theta_zero, one_mul, zero_add, dividedPower_theta_one] at h

/-- Every element of `f` is a finite sum of elements `θ_i^(n) u` with `e'_i (u) = 0`: an
additive property that holds for these holds for all elements. -/
theorem kashiwara_induction (i : I) {P : LusztigAlgebraB C → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hstr : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      P (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
        u))
    (x : LusztigAlgebraB C) : P x := by
  refine Crystal.string_induction _ _ _ (stringSum_bijective C i).2 h0 hadd ?_ x
  intro n u hu
  rw [Crystal.dividedPowerInt_mulLeft, LinearMap.mulLeft_apply]
  exact hstr n u (LinearMap.mem_ker.mp hu)

/-- `f̃_i` is the only linear operator with `f̃_i (θ_i^(n) u) = θ_i^(n+1) u` for all `n` and all
`u` with `e'_i (u) = 0`. -/
theorem eq_kashiwaraF (i : I) (T : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hT : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) :
    T = kashiwaraF C i := by
  ext x
  refine kashiwara_induction C i (P := fun x => T x = kashiwaraF C i x) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro n u hu
    rw [hT n u hu, kashiwaraF_dividedPower_mul C i n hu]

/-- `ẽ_i` is the only linear operator with `ẽ_i (u) = 0` and `ẽ_i (θ_i^(n+1) u) = θ_i^(n) u` for
all `n` and all `u` with `e'_i (u) = 0`. -/
theorem eq_kashiwaraE (i : I) (T : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hT0 : ∀ u : LusztigAlgebraB C, der C i u = 0 → T u = 0)
    (hT : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) :
    T = kashiwaraE C i := by
  ext x
  refine kashiwara_induction C i (P := fun x => T x = kashiwaraE C i x) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro n u hu
    rcases n with _ | n
    · rw [dividedPower_theta_zero, one_mul, hT0 u hu, kashiwaraE_apply_of_der_eq_zero C i hu]
    · rw [hT n u hu, kashiwaraE_dividedPower_succ_mul C i n hu]

/-- `ẽ_i f̃_i = 1`. -/
theorem kashiwaraE_comp_kashiwaraF (i : I) :
    kashiwaraE C i ∘ₗ kashiwaraF C i = LinearMap.id :=
  Crystal.stringShift_neg_one_comp_one _ _ _ (stringSum_bijective C i)

/-- `ẽ_i (f̃_i x) = x`. -/
theorem kashiwaraE_kashiwaraF_apply (i : I) (x : LusztigAlgebraB C) :
    kashiwaraE C i (kashiwaraF C i x) = x :=
  LinearMap.congr_fun (kashiwaraE_comp_kashiwaraF C i) x

/-- `f̃_i` is injective. -/
theorem kashiwaraF_injective (i : I) : Function.Injective (kashiwaraF C i) :=
  Function.LeftInverse.injective (kashiwaraE_kashiwaraF_apply C i)

/-- The kernel of `ẽ_i` is the kernel of `e'_i`. -/
theorem ker_kashiwaraE (i : I) : LinearMap.ker (kashiwaraE C i) = LinearMap.ker (der C i) :=
  Crystal.ker_stringShift_neg_one _ _ _ (stringSum_bijective C i)

/-- `ẽ_i x = 0` exactly when `e'_i (x) = 0`. -/
theorem kashiwaraE_eq_zero_iff (i : I) (x : LusztigAlgebraB C) :
    kashiwaraE C i x = 0 ↔ der C i x = 0 := by
  rw [← LinearMap.mem_ker, ker_kashiwaraE, LinearMap.mem_ker]

/-- `x - f̃_i ẽ_i x` is killed by `e'_i`: it is the component of `x` of string length zero. -/
theorem der_sub_kashiwaraF_kashiwaraE (i : I) (x : LusztigAlgebraB C) :
    der C i (x - kashiwaraF C i (kashiwaraE C i x)) = 0 :=
  LinearMap.mem_ker.mp
    (Crystal.sub_stringShift_one_neg_one_mem _ _ _ (stringSum_bijective C i) x)

/-- `f̃_i ẽ_i` fixes `θ_i^(n+1) u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_kashiwaraE_dividedPower_succ_mul (i : I) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    kashiwaraF C i (kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (n + 1) * u := by
  rw [kashiwaraE_dividedPower_succ_mul C i n hu, kashiwaraF_dividedPower_mul C i n hu]

/-- `f̃_i^n u = θ_i^(n) u` when `e'_i (u) = 0`. -/
theorem kashiwaraF_pow_apply_of_der_eq_zero (i : I) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    (kashiwaraF C i ^ n) u =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
        u := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, dividedPower_theta_zero, one_mul]
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, kashiwaraF_dividedPower_mul C i n hu]

end LusztigAlgebraB

end QuantumGroup


end

section

/-!
## Values of Kashiwara's operators on `f`

The values of `f̃_i = kashiwaraF C i` and `ẽ_i = kashiwaraE C i` on `1`, on the divided powers
`θ_i^(n)`, on the generators and on the monomials `θ_i θ_j`, `θ_j θ_i` with `j ≠ i`; and the
facts that `f̃_i` is not left multiplication by `θ_i` and `ẽ_i` is not `e'_i`.

Here `θ_i^(n)` is `dividedPowerB (q ^ d i) (theta C i) n`, with `q` the unit `RatFunc.X` of `ℚ(q)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `ẽ_i 1 = 0`. -/
theorem kashiwaraE_one (i : I) : kashiwaraE C i 1 = 0 :=
  kashiwaraE_apply_of_der_eq_zero C i (der_one C i)

/-- A monomial in the operators `ẽ_i` applied to `1` is `1` or `0`. -/
theorem kashiwaraE_monomial_one (l : List I) :
    (l.map (kashiwaraE C)).prod 1 = 1 ∨ (l.map (kashiwaraE C)).prod 1 = 0 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases ih with h | h
    · rw [h, kashiwaraE_one]
      exact Or.inr rfl
    · rw [h, map_zero]
      exact Or.inr rfl

/-- `f̃_i 1 = θ_i`. -/
theorem kashiwaraF_one (i : I) : kashiwaraF C i 1 = theta C i := by
  rw [kashiwaraF_apply_of_der_eq_zero C i (der_one C i), mul_one]

/-- `f̃_i^n 1 = θ_i^(n)`. -/
theorem kashiwaraF_pow_one (i : I) (n : ℕ) :
    (kashiwaraF C i ^ n) 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n := by
  rw [kashiwaraF_pow_apply_of_der_eq_zero C i n (der_one C i), mul_one]

/-- `f̃_i θ_i^(n) = θ_i^(n+1)`. -/
theorem kashiwaraF_dividedPower (i : I) (n : ℕ) :
    kashiwaraF C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (n + 1) := by
  have h := kashiwaraF_dividedPower_mul C i n (der_one C i)
  rwa [mul_one, mul_one] at h

/-- `ẽ_i θ_i^(n+1) = θ_i^(n)`. -/
theorem kashiwaraE_dividedPower_succ (i : I) (n : ℕ) :
    kashiwaraE C i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n := by
  have h := kashiwaraE_dividedPower_succ_mul C i n (der_one C i)
  rwa [mul_one, mul_one] at h

/-- `ẽ_i θ_i = 1`. -/
theorem kashiwaraE_theta (i : I) : kashiwaraE C i (theta C i) = 1 := by
  have h := kashiwaraE_theta_mul C i (der_one C i)
  rwa [mul_one] at h

/-- `f̃_i θ_i = θ_i^(2)`. -/
theorem kashiwaraF_theta (i : I) :
    kashiwaraF C i (theta C i) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) 2 := by
  have h := kashiwaraF_dividedPower C i 1
  rwa [dividedPower_theta_one] at h

/-- `f̃_i θ_j = θ_i θ_j` for `j ≠ i`. -/
theorem kashiwaraF_theta_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraF C i (theta C j) = theta C i * theta C j :=
  kashiwaraF_apply_of_der_eq_zero C i (der_theta_of_ne C h)

/-- `ẽ_i θ_j = 0` for `j ≠ i`. -/
theorem kashiwaraE_theta_of_ne {i j : I} (h : j ≠ i) : kashiwaraE C i (theta C j) = 0 :=
  kashiwaraE_apply_of_der_eq_zero C i (der_theta_of_ne C h)

/-- `ẽ_i (θ_i θ_j) = θ_j` for `j ≠ i`. -/
theorem kashiwaraE_theta_mul_theta_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraE C i (theta C i * theta C j) = theta C j :=
  kashiwaraE_theta_mul C i (der_theta_of_ne C h)

/-- `ẽ_i (θ_j θ_i) = q^(-i·j) θ_j` for `j ≠ i`: the string decomposition of `θ_j θ_i` is
`(θ_j θ_i - q^(-i·j) θ_i θ_j) + θ_i (q^(-i·j) θ_j)`. -/
theorem kashiwaraE_theta_mul_theta_of_ne' {i j : I} (h : j ≠ i) :
    kashiwaraE C i (theta C j * theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j := by
  have e : theta C j * theta C i =
      (theta C j * theta C i -
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j)) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j) := by
    abel
  rw [e, map_add, kashiwaraE_apply_of_der_eq_zero C i (der_theta_mul_theta_sub C h), zero_add,
    map_smul, kashiwaraE_theta_mul_theta_of_ne C h]

/-- `f̃_i (θ_j θ_i) = θ_i (θ_j θ_i - q^(-i·j) θ_i θ_j) + q^(-i·j) θ_i^(2) θ_j` for `j ≠ i`. -/
theorem kashiwaraF_theta_mul_theta_of_ne' {i j : I} (h : j ≠ i) :
    kashiwaraF C i (theta C j * theta C i) =
      theta C i * (theta C j * theta C i -
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j)) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) 2 *
          theta C j) := by
  have e : theta C j * theta C i =
      (theta C j * theta C i -
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j)) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j) := by
    abel
  have h1 := kashiwaraF_dividedPower_mul C i 1 (der_theta_of_ne C h)
  rw [dividedPower_theta_one] at h1
  conv_lhs => rw [e]
  rw [map_add, kashiwaraF_apply_of_der_eq_zero C i (der_theta_mul_theta_sub C h), map_smul, h1]

/-- `ẽ_i (θ_i²) = [2]_(q_i) θ_i`. -/
theorem kashiwaraE_theta_sq (i : I) :
    kashiwaraE C i (theta C i ^ 2) =
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 • theta C i := by
  have h := kashiwaraE_dividedPower_succ C i 1
  rw [dividedPower_theta_one] at h
  rw [theta_pow_eq_smul_dividedPower, map_smul, h, qFactorial_two, qInt_two]

/-- `e'_i (θ_i²) = q_i⁻¹ [2]_(q_i) θ_i`. -/
theorem der_theta_sq (i : I) :
    der C i (theta C i ^ 2) =
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) *
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2) • theta C i := by
  have h := der_theta_pow_succ C i 1
  rw [pow_one] at h
  rw [h]
  norm_num

/-- Kashiwara's operator `ẽ_i` is not the skew derivation `e'_i`: they differ on `θ_i²`. -/
theorem kashiwaraE_ne_der (i : I) : kashiwaraE C i ≠ der C i := by
  intro h
  have h1 := kashiwaraE_theta_sq C i
  rw [h, der_theta_sq] at h1
  have h2 : ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) - 1) *
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 = 0 := by
    have h3 := sub_eq_zero.mpr h1
    rw [← sub_smul] at h3
    rcases smul_eq_zero.mp h3 with h4 | h4
    · rw [sub_mul, one_mul]
      exact h4
    · exact absurd h4 (theta_ne_zero C i)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (RatFunc.X : RatFunc ℚ) ^ C.d i = 1 := by
      have h5 := sub_eq_zero.mp h3
      rw [Units.val_inv_eq_inv_val, inv_eq_one, Units.val_pow_eq_pow_val, Units.val_mk0] at h5
      exact h5
    exact LusztigFree.X_pow_ne_one (C.d_pos i).ne' h4
  · exact qInt_X_pow_ne_zero (C.d_pos i) 1 (by norm_num; exact h3)

/-- Kashiwara's operator `f̃_i` is not left multiplication by `θ_i`: they differ on `θ_i`, where
`f̃_i θ_i = θ_i^(2) = θ_i² / [2]_(q_i)`. -/
theorem kashiwaraF_ne_mulLeft (i : I) :
    kashiwaraF C i ≠ LinearMap.mulLeft (RatFunc ℚ) (theta C i) := by
  intro h
  have h1 := kashiwaraF_theta C i
  rw [h, LinearMap.mulLeft_apply, ← sq, theta_pow_eq_smul_dividedPower C i 2] at h1
  have h3 : (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 - 1) •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) 2 =
      0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · rw [qFactorial_two, sub_eq_zero, ← qInt_two] at h4
    exact qInt_two_X_pow_ne_one (C.d_pos i) h4
  · exact dividedPower_theta_ne_zero C i 2 h4

/-- `f̃_i f̃_j 1 = θ_i θ_j` for `j ≠ i`. -/
theorem kashiwaraF_kashiwaraF_one_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraF C i (kashiwaraF C j 1) = theta C i * theta C j := by
  rw [kashiwaraF_one, kashiwaraF_theta_of_ne C h]

/-- The operators `f̃_i` and `f̃_j` do not commute when `i · j ≠ 0` and `j ≠ i`: they differ
on `1`. -/
theorem kashiwaraF_kashiwaraF_one_ne {i j : I} (h : j ≠ i) (hp : C.pairing i j ≠ 0) :
    kashiwaraF C i (kashiwaraF C j 1) ≠ kashiwaraF C j (kashiwaraF C i 1) := by
  rw [kashiwaraF_kashiwaraF_one_of_ne C h, kashiwaraF_kashiwaraF_one_of_ne C h.symm]
  exact theta_mul_theta_ne_comm C h hp

end LusztigAlgebraB

end QuantumGroup


end

section

/-!
## Kashiwara's operators shift the weight

On Lusztig's algebra `f` the operator `f̃_i = kashiwaraF C i` maps the weight space `f_ν` into
`f_(ν+i)`, and `ẽ_i = kashiwaraE C i` maps `f_(ν+i)` into `f_ν` and kills `f_ν` when `i` does not
occur in `ν`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `f̃_i` maps `f_ν` into `f_(ν+i)`. -/
theorem kashiwaraF_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : kashiwaraF C i x ∈ weightSpace C (ν + Finsupp.single i 1) := by
  rw [weightSpace_eq_span_weightStrings C i ν] at hx
  refine Submodule.span_induction
    (p := fun x _ => kashiwaraF C i x ∈ weightSpace C (ν + Finsupp.single i 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, μ, u, hμ, hu, hder, rfl⟩
    rw [kashiwaraF_dividedPower_mul C i n hder]
    have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) i (n + 1)) hu
    rwa [add_comm, Finsupp.single_add, ← add_assoc, hμ] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `ẽ_i` maps `f_(ν+i)` into `f_ν`. -/
theorem kashiwaraE_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (ν + Finsupp.single i 1)) : kashiwaraE C i x ∈ weightSpace C ν := by
  rw [weightSpace_eq_span_weightStrings C i] at hx
  refine Submodule.span_induction
    (p := fun x _ => kashiwaraE C i x ∈ weightSpace C ν) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, μ, u, hμ, hu, hder, rfl⟩
    rcases n with _ | n
    · rw [dividedPower_theta_zero, one_mul, kashiwaraE_apply_of_der_eq_zero C i hder]
      exact zero_mem _
    · rw [kashiwaraE_dividedPower_succ_mul C i n hder]
      have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) i n) hu
      rw [Finsupp.single_add, ← add_assoc] at hμ
      rwa [add_comm, add_right_cancel hμ] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `ẽ_i` kills `f_ν` when `i` does not occur in `ν`. -/
theorem kashiwaraE_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (hν : ν i = 0) : kashiwaraE C i x = 0 :=
  kashiwaraE_apply_of_der_eq_zero C i (der_eq_zero_of_mem_weightSpace C i hx hν)

/-- `ẽ_i^n f̃_i^n = 1`. -/
theorem kashiwaraE_pow_kashiwaraF_pow_apply (i : I) (n : ℕ) (x : LusztigAlgebraB C) :
    (kashiwaraE C i ^ n) ((kashiwaraF C i ^ n) x) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      kashiwaraE_kashiwaraF_apply, ih]

/-- The functional `x ↦ (1, ẽ_i^n x)` kills the weight spaces `f_μ` with `μ ≠ n i`. -/
theorem form_one_kashiwaraE_pow_eq_zero (i : I) (n : ℕ) {μ : I →₀ ℕ}
    (hμ : μ ≠ Finsupp.single i n) {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C μ) :
    form C 1 ((kashiwaraE C i ^ n) x) = 0 := by
  induction n generalizing μ x with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    exact form_one_eq_zero_of_mem_weightSpace C (by simpa using hμ) hx
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    by_cases h0 : μ i = 0
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C i hx h0, map_zero, map_zero]
    · have hμ' := Finsupp.sub_add_single_one_cancel h0
      rw [← hμ'] at hx
      refine ih ?_ (kashiwaraE_mem_weightSpace C i hx)
      intro h
      apply hμ
      rw [← hμ', h, ← Finsupp.single_add]

end LusztigAlgebraB

end QuantumGroup


end
