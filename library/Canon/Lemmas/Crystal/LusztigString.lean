/-
Lusztig's algebra `f`: strings along `θ_i`, nonvanishing, weight spaces.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.Crystal.StringShift
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LaurentExpansion

/-!
# Strings, values and weights in Lusztig's algebra `f`

The string decomposition of `f` along a generator `θ_i` for the twisted derivation `e'_i`,
first values and nonvanishing statements in `f`, and the weight spaces of `f` with their
behaviour under `θ_i`, `e'_i` and the strings.
-/

section

/-!
## The string decomposition of `f` along `θ_i`

For a Cartan datum `C` and an index `i`, Kashiwara's twisted derivation `e'_i` of Lusztig's
algebra `f` (`LusztigAlgebraB.der C i`) is locally nilpotent and satisfies
`e'_i (θ_i x) = x + q_i⁻² θ_i e'_i (x)` with `q_i = q ^ d i`.  Hence every element of `f` is
uniquely a finite sum `∑ n, θ_i^(n) u_n` with `e'_i (u_n) = 0`, where `θ_i^(n)` is the divided
power at `q_i`.

## Main results

* `QuantumGroup.LusztigFree.exists_der_pow_eq_zero`,
  `QuantumGroup.LusztigAlgebraB.exists_der_pow_eq_zero`: local nilpotency of `e'_i`, by the
  length of monomials.
* `QuantumGroup.qInt_X_pow_ne_zero`: the quantum integers at `q ^ d`, `d > 0`, do not vanish.
* `QuantumGroup.LusztigAlgebraB.stringSum_bijective`: the string decomposition.
* `QuantumGroup.LusztigAlgebraB.stringShift_dividedPower_mul`: the values of the shifts along
  the strings on `θ_i^(n) u`, `e'_i (u) = 0`.
-/

namespace QuantumGroup

/-- No quantum integer `[n + 1]` vanishes at a positive power of the indeterminate of `ℚ(q)`. -/
theorem qInt_X_pow_ne_zero {d : ℕ} (hd : 0 < d) (n : ℕ) :
    qInt ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ d) ((n : ℤ) + 1) ≠ 0 := by
  set v : (RatFunc ℚ)ˣ := (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ d with hv
  have hpow : ∀ m : ℕ, m ≠ 0 → v ^ m ≠ 1 := by
    intro m hm h
    have h2 := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
    simp only [hv, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← pow_mul] at h2
    exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero hd.ne' hm) h2
  have hsub : (v : RatFunc ℚ) - (v : RatFunc ℚ)⁻¹ ≠ 0 := by
    intro h
    have h1 : (v : RatFunc ℚ) = (v : RatFunc ℚ)⁻¹ := sub_eq_zero.mp h
    have h2 : (v : RatFunc ℚ) * (v : RatFunc ℚ) = 1 := by
      nth_rewrite 2 [h1]
      exact mul_inv_cancel₀ v.ne_zero
    have h3 : v ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_two, h2]
    exact hpow 2 two_ne_zero h3
  intro h0
  rw [qInt_eq_zero_iff v hsub] at h0
  have h4 : v ^ (2 * (n + 1)) = 1 := by
    have : (2 * ((n : ℤ) + 1)) = ((2 * (n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast] at h0
    exact h0
  exact hpow _ (by omega) h4


namespace LusztigFree

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- The span of the monomials of length less than `n` in the free algebra. -/
noncomputable def lengthLT (I : Type*) (n : ℕ) : Submodule (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w : List I, w.length < n ∧ x = word w}

/-- Left multiplication by a generator raises the length by one. -/
theorem ι_mul_mem_lengthLT (j : I) {n : ℕ} {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ lengthLT I n) : ι (RatFunc ℚ) j * x ∈ lengthLT I (n + 1) := by
  unfold lengthLT at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨j :: w, by simpa using hw, (word_cons j w)⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- The spans of short monomials increase with the length bound. -/
theorem lengthLT_mono {m n : ℕ} (h : m ≤ n) : lengthLT I m ≤ lengthLT I n :=
  Submodule.span_mono fun _ ⟨w, hw, hx⟩ => ⟨w, lt_of_lt_of_le hw h, hx⟩

/-- The skew derivation `_i r` sends a monomial of length less than `n + 1` into the span of the
monomials of length less than `n`. -/
theorem der_word_mem_lengthLT (i : I) (w : List I) (n : ℕ) (hw : w.length < n + 1) :
    der C i (word w) ∈ lengthLT I n := by
  classical
  induction w generalizing n with
  | nil => rw [word_nil, der_one]; exact zero_mem _
  | cons j w ih =>
    rw [word_cons, der_ι_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      rintro rfl
      simp at hw
    have hw' : w.length < m + 1 := by simpa using hw
    refine add_mem ?_ (Submodule.smul_mem _ _ (ι_mul_mem_lengthLT j (ih m hw')))
    split_ifs
    · exact Submodule.subset_span ⟨w, hw', rfl⟩
    · exact zero_mem _

/-- The skew derivation `_i r` lowers the length filtration by one step. -/
theorem der_mem_lengthLT (i : I) {n : ℕ} {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ lengthLT I (n + 1)) : der C i x ∈ lengthLT I n := by
  unfold lengthLT at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact der_word_mem_lengthLT C i w n hw
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The `n`-th power of `_i r` kills the span of the monomials of length less than `n`. -/
theorem der_pow_eq_zero_of_mem_lengthLT (i : I) (n : ℕ) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ lengthLT I n) : (der C i ^ n) x = 0 := by
  induction n generalizing x with
  | zero =>
    have : lengthLT I 0 = ⊥ := by
      unfold lengthLT
      rw [Submodule.span_eq_bot]
      rintro x ⟨w, hw, -⟩
      simp at hw
    rw [this, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (der_mem_lengthLT C i hx)

/-- Every element of the free algebra lies in the span of the monomials of bounded length. -/
theorem exists_mem_lengthLT (x : FreeAlgebra (RatFunc ℚ) I) : ∃ n, x ∈ lengthLT I n := by
  induction x using induction_word with
  | hw w => exact ⟨w.length + 1, Submodule.subset_span ⟨w, Nat.lt_succ_self _, rfl⟩⟩
  | hadd x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, add_mem (lengthLT_mono (le_max_left m n) hm)
      (lengthLT_mono (le_max_right m n) hn)⟩
  | hsmul a x hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, Submodule.smul_mem _ a hm⟩

/-- The skew derivation `_i r` of the free algebra is locally nilpotent. -/
theorem exists_der_pow_eq_zero (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    ∃ n, (der C i ^ n) x = 0 := by
  obtain ⟨n, hn⟩ := exists_mem_lengthLT x
  exact ⟨n, der_pow_eq_zero_of_mem_lengthLT C i n hn⟩

end LusztigFree

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The powers of `e'_i` on `f` are induced by those on the free algebra. -/
theorem der_pow_mk (i : I) (n : ℕ) (x : FreeAlgebra (RatFunc ℚ) I) :
    (der C i ^ n) (mk C x) = mk C ((LusztigFree.der C i ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : der C i (mk C x) = mk C (LusztigFree.der C i x) := rfl
    rw [pow_succ, Module.End.mul_apply, h, ih, pow_succ, Module.End.mul_apply]

/-- The skew derivation `e'_i` of `f` is locally nilpotent. -/
theorem exists_der_pow_eq_zero (i : I) (x : LusztigAlgebraB C) : ∃ n, (der C i ^ n) x = 0 := by
  have hsurj : Function.Surjective (mk C) := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨n, hn⟩ := LusztigFree.exists_der_pow_eq_zero C i y
  exact ⟨n, by rw [der_pow_mk, hn, map_zero]⟩

/-- Kashiwara's rule for `e'_i` and `θ_i`, with the unit `q_i = q ^ d i`:
`e'_i (θ_i x) = x + q_i⁻² θ_i e'_i (x)`. -/
theorem der_theta_mul_self (i : I) (x : LusztigAlgebraB C) :
    der C i (theta C i * x) = x +
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i) ^ (-2 : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (theta C i * der C i x) := by
  classical
  have hsurj : Function.Surjective (mk C) := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨y, rfl⟩ := hsurj x
  have h : ∀ z, der C i (mk C z) = mk C (LusztigFree.der C i z) := fun _ => rfl
  rw [theta, ← map_mul, h, LusztigFree.der_ι_mul, if_pos rfl, map_add, map_smul, map_mul, h]
  congr 2
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, CartanDatum.pairing,
    C.cartan_diag, ← zpow_natCast, ← zpow_mul, mul_neg]

/-- The string decomposition of `f` along `θ_i`: every element is uniquely a finite sum
`∑ n, θ_i^(n) u_n` with `e'_i (u_n) = 0`. -/
theorem stringSum_bijective (i : I) :
    Function.Bijective (Crystal.stringSum
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
      (fun _ => LinearMap.ker (der C i)) (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) 0) :=
  Crystal.qder_stringSum_bijective (der_theta_mul_self C i) (qInt_X_pow_ne_zero (C.d_pos i))
    (exists_der_pow_eq_zero C i)

/-- The shift by `d` along the `θ_i`-strings of `f` sends `θ_i^(n) u`, for `e'_i (u) = 0`, to
`θ_i^(n+d) u`, read as `0` when `n + d` is negative. -/
theorem stringShift_dividedPower_mul (i : I) (d : ℤ) (n : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    Crystal.stringShift ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
      (fun _ => LinearMap.ker (der C i)) (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) d
      (dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
        (theta C i) n * u) =
      if 0 ≤ (n : ℤ) + d then
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i) (theta C i)
          ((n : ℤ) + d).toNat * u
      else 0 :=
  Crystal.qder_stringShift_apply (der_theta_mul_self C i) (qInt_X_pow_ne_zero (C.d_pos i))
    (exists_der_pow_eq_zero C i) d n hu

end LusztigAlgebraB

end QuantumGroup


end

section

/-!
## Nonvanishing in Lusztig's algebra `f`

The algebra `f` is nonzero, its generators `θ_i` and their powers are nonzero, and two generators
`θ_i`, `θ_j` with `i · j ≠ 0` do not commute.  These facts are read off from the form and from
the skew derivations `e'_i = LusztigAlgebraB.der C i`.
-/

namespace QuantumGroup

/-- A nonzero integer power of `q` is not `1` in `ℚ(q)`. -/
theorem X_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at h
    exact LusztigFree.X_pow_ne_one (by simpa using hn) h
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    exact LusztigFree.X_pow_ne_one (by simpa using hn) h

/-- `q^d + q^(-d)` is nonzero in `ℚ(q)`. -/
theorem X_pow_add_inv_ne_zero (d : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ d + ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : (RatFunc.X : RatFunc ℚ) ^ d * (RatFunc.X : RatFunc ℚ) ^ d = -1 := by
    have h2 : ((RatFunc.X : RatFunc ℚ) ^ d + ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹) * RatFunc.X ^ d =
        0 := by rw [h, zero_mul]
    rw [add_mul, inv_mul_cancel₀ hX] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (4 * d) = 1 := by
    have h4 : (RatFunc.X : RatFunc ℚ) ^ (4 * d) =
        (RatFunc.X ^ d * RatFunc.X ^ d) * (RatFunc.X ^ d * RatFunc.X ^ d) := by ring
    rw [h4, h1]
    norm_num
  by_cases hd : d = 0
  · subst hd
    norm_num at h
  · exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero (by norm_num) hd) h3

/-- `q^m + q^(-m)` and `q^n + q^(-n)` differ in `ℚ(q)` when `m ≠ n`. -/
theorem X_pow_add_inv_ne {m n : ℕ} (h : m ≠ n) :
    (RatFunc.X : RatFunc ℚ) ^ m + ((RatFunc.X : RatFunc ℚ) ^ m)⁻¹ ≠
      (RatFunc.X : RatFunc ℚ) ^ n + ((RatFunc.X : RatFunc ℚ) ^ n)⁻¹ := by
  intro h0
  have hm : (RatFunc.X : RatFunc ℚ) ^ m ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hn : (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : ((RatFunc.X : RatFunc ℚ) ^ m - RatFunc.X ^ n) *
      ((RatFunc.X : RatFunc ℚ) ^ m * RatFunc.X ^ n - 1) = 0 := by
    have h2 : ((RatFunc.X : RatFunc ℚ) ^ m - RatFunc.X ^ n) *
        ((RatFunc.X : RatFunc ℚ) ^ m * RatFunc.X ^ n - 1) =
        ((RatFunc.X : RatFunc ℚ) ^ m * RatFunc.X ^ n) *
          (((RatFunc.X : RatFunc ℚ) ^ m + ((RatFunc.X : RatFunc ℚ) ^ m)⁻¹) -
            ((RatFunc.X : RatFunc ℚ) ^ n + ((RatFunc.X : RatFunc ℚ) ^ n)⁻¹)) := by
      field_simp
      ring
    rw [h2, h0, sub_self, mul_zero]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : (RatFunc.X : RatFunc ℚ) ^ ((m : ℤ) - (n : ℤ)) = 1 := by
      rw [zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast, sub_eq_zero.mp h2,
        div_self hn]
    exact X_zpow_ne_one (sub_ne_zero.mpr (by exact_mod_cast h)) h3
  · rw [← pow_add, sub_eq_zero] at h2
    exact LusztigFree.X_pow_ne_one (by omega) h2

/-- The quantum factorials at `q ^ d`, `d > 0`, are nonzero in `ℚ(q)`. -/
theorem qFactorial_X_pow_ne_zero {d : ℕ} (hd : 0 < d) (n : ℕ) :
    qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) n ≠ 0 := by
  rw [qFactorial]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => qInt_X_pow_ne_zero hd k

/-- The quantum integer `[2]` at `q ^ d`, `d > 0`, is not `1` in `ℚ(q)`. -/
theorem qInt_two_X_pow_ne_one {d : ℕ} (hd : 0 < d) :
    qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) 2 ≠ 1 := by
  intro h
  rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0] at h
  have hX : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : (RatFunc.X : RatFunc ℚ) ^ (2 * d) + 1 = RatFunc.X ^ d := by
    have h2 : ((RatFunc.X : RatFunc ℚ) ^ d + ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹) * RatFunc.X ^ d =
        1 * RatFunc.X ^ d := by rw [h]
    rw [add_mul, inv_mul_cancel₀ hX, one_mul, ← pow_add, ← two_mul] at h2
    exact h2
  have h2 : (Polynomial.X : Polynomial ℚ) ^ (2 * d) + Polynomial.C 1 = Polynomial.X ^ d := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_add, map_pow, map_pow, RatFunc.algebraMap_X, map_one, map_one]
    exact h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_X_pow] at h3
  omega

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Lusztig's algebra `f` is not the zero ring: `(1, 1) = 1`. -/
instance instNontrivial : Nontrivial (LusztigAlgebraB C) :=
  ⟨⟨1, 0, fun h => by
    have h1 := form_one_one C
    rw [h, map_zero] at h1
    exact zero_ne_one h1⟩⟩

/-- `(θ_i, θ_i) = (1 - q_i²)⁻¹`. -/
theorem form_theta_theta_self (i : I) :
    form C (theta C i) (theta C i) = (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  classical
  have h := form_theta_mul C i 1 (theta C i)
  rwa [mul_one, der_theta, if_pos rfl, form_one_one, mul_one] at h

/-- The generators `θ_i` of `f` are nonzero. -/
theorem theta_ne_zero (i : I) : theta C i ≠ 0 := by
  intro h
  have h1 := form_theta_theta_self C i
  rw [h, map_zero] at h1
  exact inv_ne_zero (LusztigFree.one_sub_sq_ne_zero C i) h1.symm

/-- `e'_i (θ_j) = 0` for `j ≠ i`. -/
theorem der_theta_of_ne {i j : I} (h : j ≠ i) : der C i (theta C j) = 0 := by
  classical
  rw [der_theta, if_neg h]

/-- `e'_i (θ_i θ_j) = θ_j` for `j ≠ i`. -/
theorem der_theta_mul_theta_of_ne {i j : I} (h : j ≠ i) :
    der C i (theta C i * theta C j) = theta C j := by
  classical
  rw [der_theta_mul, if_pos rfl, der_theta, if_neg h, mul_zero, smul_zero, add_zero]

/-- `e'_i (θ_j θ_i) = q^(-i·j) θ_j` for `j ≠ i`. -/
theorem der_theta_mul_theta_of_ne' {i j : I} (h : j ≠ i) :
    der C i (theta C j * theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j := by
  classical
  rw [der_theta_mul, if_neg h, der_theta, if_pos rfl, mul_one, zero_add]

/-- For `j ≠ i` the element `θ_j θ_i - q^(-i·j) θ_i θ_j` is killed by `e'_i`. -/
theorem der_theta_mul_theta_sub {i j : I} (h : j ≠ i) :
    der C i (theta C j * theta C i -
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C i * theta C j)) = 0 := by
  rw [map_sub, map_smul, der_theta_mul_theta_of_ne C h, der_theta_mul_theta_of_ne' C h, sub_self]

/-- `θ_i θ_j ≠ 0` for `j ≠ i`. -/
theorem theta_mul_theta_ne_zero {i j : I} (h : j ≠ i) : theta C i * theta C j ≠ 0 := by
  intro h0
  have h1 := der_theta_mul_theta_of_ne C h
  rw [h0, map_zero] at h1
  exact theta_ne_zero C j h1.symm

/-- Two generators `θ_i`, `θ_j` of `f` with `i · j ≠ 0` and `j ≠ i` do not commute. -/
theorem theta_mul_theta_ne_comm {i j : I} (h : j ≠ i) (hp : C.pairing i j ≠ 0) :
    theta C i * theta C j ≠ theta C j * theta C i := by
  intro h0
  have h1 := der_theta_mul_theta_of_ne C h
  rw [h0, der_theta_mul_theta_of_ne' C h] at h1
  have h2 : ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) - 1) • theta C j = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact X_zpow_ne_one (neg_ne_zero.mpr hp) (sub_eq_zero.mp h3)
  · exact theta_ne_zero C j h3

/-- `e'_i (θ_i^(n+1)) = q_i^(-n) [n+1]_(q_i) θ_i^n`. -/
theorem der_theta_pow_succ (i : I) (n : ℕ) :
    der C i (theta C i ^ (n + 1)) =
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(n : ℤ)) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n : ℤ) + 1)) •
        theta C i ^ n := by
  have h := Crystal.qder_pow_mul (der_theta_mul_self C i) n 1
  rwa [mul_one, mul_one, der_one, mul_zero, smul_zero, zero_add] at h

/-- The powers of a generator `θ_i` of `f` are nonzero. -/
theorem theta_pow_ne_zero (i : I) (n : ℕ) : theta C i ^ n ≠ 0 := by
  induction n with
  | zero => rw [pow_zero]; exact one_ne_zero
  | succ n ih =>
    intro h
    have h1 := der_theta_pow_succ C i n
    rw [h, map_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Units.ne_zero _ h3
      · exact qInt_X_pow_ne_zero (C.d_pos i) n h3
    · exact ih h2

/-- `θ_i^n = [n]_(q_i)! θ_i^(n)`. -/
theorem theta_pow_eq_smul_dividedPower (i : I) (n : ℕ) :
    theta C i ^ n =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n :=
  (qFactorial_smul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) n)).symm

/-- The divided powers `θ_i^(n)` of a generator of `f` are nonzero. -/
theorem dividedPower_theta_ne_zero (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ≠
      0 := by
  intro h
  have h1 := theta_pow_eq_smul_dividedPower C i n
  rw [h, smul_zero] at h1
  exact theta_pow_ne_zero C i n h1

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing_zero_one : (CartanDatum.typeA 2).pairing 0 1 = -1 := by
  decide

end LusztigAlgebraB

end QuantumGroup


end

section

/-!
## Weight spaces of `f` and the strings of `θ_i`

The weight spaces `f_ν = LusztigAlgebraB.weightSpace C ν` are multiplicative, the generator `θ_i`
has weight `i`, and the skew derivation `e'_i = LusztigAlgebraB.der C i` maps `f_(ν+i)` into `f_ν`
and kills `f_ν` when `i` does not occur in `ν`.  It follows that the string decomposition is
homogeneous: `f_ν` is spanned by the elements `θ_i^(n) u` with `u` in `f_(ν-ni)` and
`e'_i (u) = 0`.
-/

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*}

/-- The empty word has weight `0`. -/
theorem weight_nil : weight ([] : List I) = 0 := by
  simp [weight]

/-- The weight of `j :: w` is `j` plus the weight of `w`. -/
theorem weight_cons (j : I) (w : List I) : weight (j :: w) = Finsupp.single j 1 + weight w := by
  simp [weight]

/-- The weight of a concatenation is the sum of the weights. -/
theorem weight_append (u w : List I) : weight (u ++ w) = weight u + weight w := by
  simp [weight]

/-- A word of weight `n i` is the word `i, i, …, i` of length `n`. -/
theorem eq_replicate_of_weight_eq_single {l : List I} {i : I} {n : ℕ}
    (h : weight l = Finsupp.single i n) : l = List.replicate n i := by
  classical
  induction l generalizing n with
  | nil =>
    rw [weight_nil] at h
    have h0 : n = 0 := by
      have h1 := DFunLike.congr_fun h i
      simpa using h1.symm
    subst h0
    rfl
  | cons j w ih =>
    rw [weight_cons] at h
    have hj : j = i := by
      by_contra hne
      have h1 := DFunLike.congr_fun h j
      simp [Finsupp.single_eq_of_ne hne] at h1
    subst hj
    have hn : n ≠ 0 := by
      intro h0
      subst h0
      have h1 := DFunLike.congr_fun h j
      simp at h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hw : weight w = Finsupp.single j m := by
      rw [Nat.succ_eq_add_one, add_comm m 1, Finsupp.single_add] at h
      exact add_left_cancel h
    rw [ih hw, List.replicate_succ]

end LusztigFree

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The class of a monomial lies in the weight space of its weight. -/
theorem mk_word_mem_weightSpace (w : List I) :
    mk C (LusztigFree.word w) ∈ weightSpace C (LusztigFree.weight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- The class in `f` of the monomial of a word is the product of the generators. -/
theorem mk_word_eq_prod (w : List I) : mk C (LusztigFree.word w) = (w.map (theta C)).prod := by
  rw [LusztigFree.word, map_list_prod, List.map_map]
  rfl

/-- A product of generators `θ_{i₁} ⋯ θ_{iᵣ}` has weight `i₁ + ⋯ + iᵣ`. -/
theorem prod_theta_mem_weightSpace (w : List I) :
    (w.map (theta C)).prod ∈ weightSpace C (LusztigFree.weight w) := by
  rw [← mk_word_eq_prod]
  exact mk_word_mem_weightSpace C w

/-- `1` has weight `0`. -/
theorem one_mem_weightSpace : (1 : LusztigAlgebraB C) ∈ weightSpace C 0 := by
  have h := mk_word_mem_weightSpace C ([] : List I)
  rwa [LusztigFree.word_nil, map_one, LusztigFree.weight_nil] at h

/-- The generator `θ_i` has weight `i`. -/
theorem theta_mem_weightSpace (i : I) : theta C i ∈ weightSpace C (Finsupp.single i 1) := by
  have h := mk_word_mem_weightSpace C [i]
  rwa [LusztigFree.word_cons, LusztigFree.word_nil, mul_one, LusztigFree.weight_cons,
    LusztigFree.weight_nil, add_zero] at h

/-- The weight spaces are multiplicative: `f_μ f_ν ⊆ f_(μ+ν)`. -/
theorem mul_mem_weightSpace {μ ν : I →₀ ℕ} {x y : LusztigAlgebraB C} (hx : x ∈ weightSpace C μ)
    (hy : y ∈ weightSpace C ν) : x * y ∈ weightSpace C (μ + ν) := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ weightSpace C (μ + ν)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => mk C (LusztigFree.word u) * y ∈ weightSpace C (LusztigFree.weight u + ν))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, rfl, rfl⟩
      rw [← map_mul, ← LusztigFree.word_append, ← LusztigFree.weight_append]
      exact mk_word_mem_weightSpace C _
    · rw [mul_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [mul_add]
      exact add_mem ha hb
    · intro a b _ hb
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a hb
  · rw [zero_mul]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [add_mul]
    exact add_mem ha hb
  · intro a b _ hb
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hb

/-- Left multiplication by `θ_i` maps `f_ν` into `f_(ν+i)`. -/
theorem theta_mul_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : theta C i * x ∈ weightSpace C (ν + Finsupp.single i 1) := by
  rw [add_comm]
  exact mul_mem_weightSpace C (theta_mem_weightSpace C i) hx

/-- The power `θ_i^n` has weight `n i`. -/
theorem theta_pow_mem_weightSpace (i : I) (n : ℕ) :
    theta C i ^ n ∈ weightSpace C (Finsupp.single i n) := by
  induction n with
  | zero =>
    rw [pow_zero, Finsupp.single_zero]
    exact one_mem_weightSpace C
  | succ n ih =>
    rw [pow_succ, Finsupp.single_add]
    exact mul_mem_weightSpace C ih (theta_mem_weightSpace C i)

/-- The divided power `θ_i^(n)` has weight `n i`. -/
theorem dividedPower_theta_mem_weightSpace (v : (RatFunc ℚ)ˣ) (i : I) (n : ℕ) :
    dividedPowerB v (theta C i) n ∈ weightSpace C (Finsupp.single i n) :=
  Submodule.smul_mem _ _ (theta_pow_mem_weightSpace C i n)

/-- On the class of a monomial `w`, `e'_i` lowers the weight by `i`, and vanishes when `i` does
not occur in `w`. -/
theorem der_mk_word (i : I) (w : List I) :
    (∀ ν : I →₀ ℕ, LusztigFree.weight w = ν + Finsupp.single i 1 →
        der C i (mk C (LusztigFree.word w)) ∈ weightSpace C ν) ∧
      (LusztigFree.weight w i = 0 → der C i (mk C (LusztigFree.word w)) = 0) := by
  classical
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one, der_one]
    exact ⟨fun ν _ => zero_mem _, fun _ => rfl⟩
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, mk_ι, der_theta_mul, LusztigFree.weight_cons]
    refine ⟨fun ν hν => ?_, fun h0 => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl]
        have hw : LusztigFree.weight w = ν := by
          rw [add_comm] at hν
          exact add_right_cancel hν
        refine add_mem (hw ▸ mk_word_mem_weightSpace C w) (Submodule.smul_mem _ _ ?_)
        by_cases h0 : ν j = 0
        · rw [ih.2 (by rw [hw]; exact h0), mul_zero]
          exact zero_mem _
        · have hν' : ν = (ν - Finsupp.single j 1) + Finsupp.single j 1 := by
            ext k
            by_cases hk : k = j
            · subst hk
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]
              omega
            · simp [Finsupp.single_eq_of_ne hk]
          have h1 := ih.1 (ν - Finsupp.single j 1) (hw.trans hν')
          have h2 := theta_mul_mem_weightSpace C j h1
          rwa [← hν'] at h2
      · rw [if_neg hj, zero_add]
        have hνj : ν j ≠ 0 := by
          have h1 := DFunLike.congr_fun hν j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hj, add_zero] at h1
          omega
        have hν' : ν = (ν - Finsupp.single j 1) + Finsupp.single j 1 := by
          ext k
          by_cases hk : k = j
          · subst hk
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hk]
        have hw : LusztigFree.weight w = (ν - Finsupp.single j 1) + Finsupp.single i 1 := by
          have h1 : Finsupp.single j 1 + LusztigFree.weight w =
              Finsupp.single j 1 + ((ν - Finsupp.single j 1) + Finsupp.single i 1) := by
            rw [hν, ← add_assoc, add_comm (Finsupp.single j 1) (ν - Finsupp.single j 1), ← hν']
          exact add_left_cancel h1
        have h2 := theta_mul_mem_weightSpace C j (ih.1 _ hw)
        rw [← hν'] at h2
        exact Submodule.smul_mem _ _ h2
    · have h1 : (Finsupp.single j 1 : I →₀ ℕ) i = 0 ∧ LusztigFree.weight w i = 0 := by
        simpa using h0
      have hj : j ≠ i := by
        intro h
        rw [h, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1.1
      rw [if_neg hj, ih.2 h1.2, mul_zero, smul_zero, add_zero]

/-- `e'_i` maps `f_(ν+i)` into `f_ν`. -/
theorem der_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (ν + Finsupp.single i 1)) : der C i x ∈ weightSpace C ν := by
  refine Submodule.span_induction (p := fun x _ => der C i x ∈ weightSpace C ν) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact (der_mk_word C i w).1 ν hw
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `e'_i` kills `f_ν` when `i` does not occur in `ν`. -/
theorem der_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (hν : ν i = 0) : der C i x = 0 := by
  refine Submodule.span_induction (p := fun x _ => der C i x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact (der_mk_word C i w).2 (by rw [hw]; exact hν)
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [map_smul, hb, smul_zero]

/-- `(1, θ_j y) = 0`: the form against `1` kills left multiples of the generators. -/
theorem form_one_theta_mul (j : I) (y : LusztigAlgebraB C) : form C 1 (theta C j * y) = 0 := by
  rw [form_symm, form_theta_mul, der_one, map_zero, mul_zero]

/-- The form against `1` kills the weight spaces `f_ν` with `ν ≠ 0`. -/
theorem form_one_eq_zero_of_mem_weightSpace {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : form C 1 x = 0 := by
  refine Submodule.span_induction (p := fun x _ => form C 1 x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    cases w with
    | nil => exact absurd (hw.symm.trans LusztigFree.weight_nil) hν
    | cons j w =>
      rw [LusztigFree.word_cons, map_mul, mk_ι]
      exact form_one_theta_mul C j _
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [map_smul, hb, smul_zero]

/-- `e'_i (θ_i^(n+1) u) = q_i^(-n) θ_i^(n) u` when `e'_i (u) = 0`. -/
theorem der_dividedPower_succ_mul (i : I) (n : ℕ) {u : LusztigAlgebraB C} (hu : der C i u = 0) :
    der C i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (n + 1) * u) =
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(n : ℤ)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * u) := by
  have h := Crystal.qder_dividedPower_mul (der_theta_mul_self C i)
    (qInt_X_pow_ne_zero (C.d_pos i)) n u
  rwa [hu, mul_zero, smul_zero, zero_add] at h

/-- The homogeneous strings of weight `ν` along `θ_i`: the elements `θ_i^(n) u` with `u` of
weight `μ`, `μ + n i = ν`, and `e'_i (u) = 0`. -/
def weightStrings (i : I) (ν : I →₀ ℕ) : Set (LusztigAlgebraB C) :=
  {x | ∃ (n : ℕ) (μ : I →₀ ℕ) (u : LusztigAlgebraB C), μ + Finsupp.single i n = ν ∧
    u ∈ weightSpace C μ ∧ der C i u = 0 ∧
    x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
      u}

/-- The homogeneous strings of weight `ν` lie in `f_ν`. -/
theorem span_weightStrings_le (i : I) (ν : I →₀ ℕ) :
    Submodule.span (RatFunc ℚ) (weightStrings C i ν) ≤ weightSpace C ν := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, μ, u, hμ, hu, -, rfl⟩
  have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) i n) hu
  rwa [add_comm, hμ] at h

/-- Every combination of homogeneous strings of weight `ν` is `e'_i` of a combination of
homogeneous strings of weight `ν + i`. -/
theorem exists_der_eq_of_mem_span_weightStrings (i : I) (ν : I →₀ ℕ) {y : LusztigAlgebraB C}
    (hy : y ∈ Submodule.span (RatFunc ℚ) (weightStrings C i ν)) :
    ∃ z ∈ Submodule.span (RatFunc ℚ) (weightStrings C i (ν + Finsupp.single i 1)),
      der C i z = y := by
  refine Submodule.span_induction
    (p := fun y _ => ∃ z ∈ Submodule.span (RatFunc ℚ)
      (weightStrings C i (ν + Finsupp.single i 1)), der C i z = y) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨n, μ, u, hμ, hu, hder, rfl⟩
    refine ⟨((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) (n + 1) * u), Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨n + 1, μ, u, ?_, hu, hder, rfl⟩), ?_⟩
    · rw [Finsupp.single_add, ← add_assoc, hμ]
    · rw [map_smul, der_dividedPower_succ_mul C i n hder, smul_smul, ← Units.val_mul,
        ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  · exact ⟨0, zero_mem _, map_zero _⟩
  · rintro a b _ _ ⟨za, hza, rfl⟩ ⟨zb, hzb, rfl⟩
    exact ⟨za + zb, add_mem hza hzb, map_add _ _ _⟩
  · rintro a b _ ⟨zb, hzb, rfl⟩
    exact ⟨a • zb, Submodule.smul_mem _ a hzb, map_smul _ _ _⟩

/-- The string decomposition is homogeneous: the weight space `f_ν` is spanned by the elements
`θ_i^(n) u` with `u` of weight `μ`, `μ + n i = ν`, and `e'_i (u) = 0`. -/
theorem weightSpace_eq_span_weightStrings (i : I) (ν : I →₀ ℕ) :
    weightSpace C ν = Submodule.span (RatFunc ℚ) (weightStrings C i ν) := by
  refine le_antisymm ?_ (span_weightStrings_le C i ν)
  suffices h : ∀ (k : ℕ) (ν : I →₀ ℕ), ν i = k →
      weightSpace C ν ≤ Submodule.span (RatFunc ℚ) (weightStrings C i ν) from h (ν i) ν rfl
  intro k
  induction k with
  | zero =>
    intro ν hν x hx
    refine Submodule.subset_span ⟨0, ν, x, by simp, hx,
      der_eq_zero_of_mem_weightSpace C i hx hν, ?_⟩
    rw [dividedPower_zero, one_mul]
  | succ k ih =>
    intro ν hν x hx
    have hν' : ν = (ν - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hk : (ν - Finsupp.single i 1 : I →₀ ℕ) i = k := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [hν'] at hx
    have hy := ih _ hk (der_mem_weightSpace C i hx)
    obtain ⟨z, hz, hzy⟩ := exists_der_eq_of_mem_span_weightStrings C i _ hy
    rw [← hν'] at hz hx
    have hxz : x - z ∈ Submodule.span (RatFunc ℚ) (weightStrings C i ν) := by
      refine Submodule.subset_span ⟨0, ν, x - z, by simp,
        sub_mem hx (span_weightStrings_le C i ν hz), ?_, ?_⟩
      · rw [map_sub, hzy, sub_self]
      · rw [dividedPower_zero, one_mul]
    have := add_mem hxz hz
    rwa [sub_add_cancel] at this

/-- `(θ_i^(n+1), θ_i^(n+1)) = (1 - q_i^(2(n+1)))⁻¹ (θ_i^(n), θ_i^(n))`. -/
theorem form_dividedPower_theta_succ (i : I) (n : ℕ) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (n + 1))
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (n + 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * (n + 1)))⁻¹ *
        form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n) := by
  have hQ := qInt_X_pow_ne_zero (C.d_pos i) n
  have h1 := mul_dividedPower (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (theta C i) (qFactorial_X_pow_ne_zero (C.d_pos i) (n + 1))
  have h2 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) (n + 1) =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n : ℤ) + 1))⁻¹ •
        (theta C i * dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n) := by
    rw [h1, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  have h3 := der_dividedPower_succ_mul C i n (der_one C i)
  rw [mul_one, mul_one] at h3
  have h4 := sub_inv_mul_qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    ((n : ℤ) + 1)
  have h6 := LinearMap.congr_fun (congrArg (form C) h2)
    (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) (n + 1))
  rw [map_smul, LinearMap.smul_apply, form_theta_mul, h3, map_smul, smul_eq_mul,
    smul_eq_mul] at h6
  rw [h6]
  have hw : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ C.d i := by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    e1] at h4
  rw [Units.val_zpow_eq_zpow_val, e1]
  generalize qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n : ℤ) + 1) = Q
    at hQ h4 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ C.d i = w at hw h4 ⊢
  have h7 : Q * (1 - w ^ 2) * w ^ n = 1 - w ^ (2 * (n + 1)) := by
    have h8 : (w : RatFunc ℚ) ^ ((n : ℤ) + 1) = w ^ (n + 1) := by
      rw [← zpow_natCast]
      push_cast
      rfl
    rw [zpow_neg, h8] at h4
    have hw' : w ^ (n + 1) ≠ 0 := pow_ne_zero _ hw
    field_simp at h4
    apply mul_left_cancel₀ hw
    linear_combination (-1 : RatFunc ℚ) * h4
  rw [zpow_neg, zpow_natCast, ← h7]
  field_simp

/-- The square length `(θ_i^(n), θ_i^(n))` of a divided power has expansion in
`1 + q ℤ[[q]]`: it is the product of the `(1 - q_i^(2s))⁻¹`, `1 ≤ s ≤ n`. -/
theorem isOnePlusExpansion_form_dividedPower_theta (i : I) (n : ℕ) :
    IsOnePlusExpansion
      (form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n)) := by
  induction n with
  | zero =>
    rw [dividedPower_zero, form_one_one]
    exact isOnePlusExpansion_one
  | succ n ih =>
    rw [form_dividedPower_theta_succ, ← pow_mul]
    exact (isOnePlusExpansion_inv_one_sub_X_pow
      (Nat.mul_ne_zero (C.d_pos i).ne' (by omega))).mul ih

end LusztigAlgebraB

end QuantumGroup


end
