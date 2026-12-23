import Canon.Algebra.Polynomial.Arithmetic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace Polynomial

/-- Pure algebra (independent of the module): the product of two linear polynomials. -/
private theorem linear_mul_linear {S : Type*} [CommRing S] (x₀ x₁ y₀ y₁ : S) :
    (C x₀ + C x₁ * X) * (C y₀ + C y₁ * X) =
      monomial 0 (x₀ * y₀) + monomial 1 (x₀ * y₁ + x₁ * y₀) + monomial 2 (x₁ * y₁) := by
  simp only [← C_mul_X_pow_eq_monomial, map_add, map_mul]; ring

/-- The zero polynomial has length one. Catalogue: nt-def-length-of-a-polynomial-len-g. -/
theorem len_zero_eq_one {R : Type*} [Semiring R] : len (0 : R[X]) = 1 := by
  simp [len]

/-- `len(X³ + 1) = 4` over any nontrivial ring. Catalogue: nt-def-length-of-a-polynomial-len-g. -/
theorem len_X_pow_three_add_one {R : Type*} [Semiring R] [Nontrivial R] :
    len (X ^ 3 + 1 : R[X]) = 4 := by
  rw [len, ← C_1, natDegree_X_pow_add_C]

/-- `ofCoeffVector k v = ∑ᵢ vᵢ Xⁱ`, by definition (the inverse of `degreeLTEquiv R k`).
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem ofCoeffVector_apply {R : Type*} [Semiring R] (k : ℕ) (v : Fin k → R) :
    ofCoeffVector k v = ∑ i : Fin k, monomial i (v i) :=
  rfl

/-- The coefficient vector determines the polynomial: `∑ aᵢ Xⁱ` over it gives back `g`.
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem ofCoeffVector_coeffVector {R : Type*} [Semiring R] (g : R[X]) :
    ofCoeffVector g.len (coeffVector g) = g := by
  simp only [ofCoeffVector_apply, coeffVector, toFn, LinearMap.pi_apply, lcoeff_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (g.coeff i)) g.len]
  exact (as_sum_range' g g.len (by simp [len])).symm

/-- No padding: the last entry of the coefficient vector of a nonzero polynomial is nonzero.
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem coeffVector_last_ne_zero {R : Type*} [Semiring R] {g : R[X]} (hg : g ≠ 0) :
    coeffVector g ⟨g.len - 1, by simp [len]⟩ ≠ 0 := by
  show g.coeff (g.len - 1) ≠ 0
  simpa [len] using hg

/-- The vector `(1, 2)` is the polynomial `1 + 2X` (constant term first).
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem ofCoeffVector_one_two : ofCoeffVector 2 ![(1 : ℤ), 2] = 1 + 2 * X := by
  simp only [ofCoeffVector_apply, Fin.sum_univ_two]
  simp [← C_mul_X_pow_eq_monomial]

/-- `ofCoeffVector` is Mathlib's `Polynomial.ofFn`: both send `v` to `∑ vᵢ Xⁱ`.
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem ofCoeffVector_eq_ofFn {R : Type*} [Semiring R] [DecidableEq R] (k : ℕ)
    (v : Fin k → R) : ofCoeffVector k v = ofFn k v := by
  ext i
  simp only [ofCoeffVector_apply, finsetSum_coeff, coeff_monomial]
  by_cases hi : i < k
  · rw [ofFn_coeff_eq_val_of_lt v hi, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h)
    · simp
  · rw [ofFn_coeff_eq_zero_of_ge v (not_lt.mp hi)]
    refine Finset.sum_eq_zero fun b _ => if_neg ?_
    intro h; exact hi (h ▸ b.2)

/-- `D(X²) = 2X`. Catalogue: nt-def-formal-derivative-of-a-polynomial. -/
theorem derivative_X_sq_eq_two_mul_X {R : Type*} [CommSemiring R] :
    derivative (X ^ 2 : R[X]) = 2 * X := by
  rw [derivative_X_sq, map_ofNat]

/-- `Y ↦ X²` sends `(1 + X) + X·Y` to `1 + X + X³`. Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerSubst_two_example :
    kroneckerSubst 2 (C (1 + X) + C X * X : ℤ[X][X]) = 1 + X + X ^ 3 := by
  simp only [kroneckerSubst, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- Kronecker multiplication: with `g = (1 + X) + X·Y`, substituting `Y ↦ X³`, squaring in `ℤ[X]`
and reading off blocks of length `3` gives `g²`. Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpack_subst_mul_example :
    kroneckerUnpack 3 (kroneckerSubst 3 (C (1 + X) + C X * X : ℤ[X][X]) *
      kroneckerSubst 3 (C (1 + X) + C X * X)) = (C (1 + X) + C X * X) * (C (1 + X) + C X * X) := by
  have e : kroneckerSubst 3 (C (1 + X) + C X * X : ℤ[X][X]) *
      kroneckerSubst 3 (C (1 + X) + C X * X) = monomial 0 1 + monomial 1 2 + monomial 2 1 +
        monomial 4 2 + monomial 5 2 + monomial 8 (1 : ℤ) := by
    simp only [kroneckerSubst, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, ← C_mul_X_pow_eq_monomial, map_one, map_ofNat]
    ring
  rw [e]
  simp only [map_add, kroneckerUnpack, lsum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  repeat rw [sum_monomial_index _ _ (by simp)]
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_one, map_ofNat,
    Nat.reduceDiv, Nat.reduceMod]
  ring

/-- Integer Kronecker substitution: `(1 + X)(1 + X)` is read back from `(1 + 4)(1 + 4) = 25`
in base `2² = 4`. Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpackInt_sq_example :
    kroneckerUnpackInt 2 ((1 + X : ℤ[X]).eval (2 ^ 2) * (1 + X : ℤ[X]).eval (2 ^ 2)).toNat =
      (1 + X) * (1 + X) := by
  have h25 : ((1 + X : ℤ[X]).eval (2 ^ 2) * (1 + X : ℤ[X]).eval (2 ^ 2)).toNat = 25 := by
    norm_num; rfl
  have hd : Nat.digits 4 25 = [1, 2, 1] := by norm_num [Nat.digits_def']
  rw [h25, kroneckerUnpackInt, show (2 : ℕ) ^ 2 = 4 by norm_num, hd]
  rw [ofCoeffVector_apply]
  rw [Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  ring

/-- Degenerate `t = 0`: block reading with blocks of length `0` sends `f` to the constant `f`
(`n / 0 = 0` and `n % 0 = n`). Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpack_zero {R : Type*} [CommSemiring R] (f : R[X]) :
    kroneckerUnpack 0 f = C f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n a =>
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
    simp

/-- Degenerate input: `0` has no base-`2ᵗ` digits and decodes to the zero polynomial.
Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpackInt_zero_right (t : ℕ) : kroneckerUnpackInt t 0 = 0 := by
  simp only [kroneckerUnpackInt, ofCoeffVector_apply]
  exact Finset.sum_eq_zero fun i _ => absurd i.2 (by simp)

end Polynomial

/-- `1` is a primitive `2⁰`-th root of unity, and the only one.
Catalogue: nt-def-primitive-root-of-unity-2. -/
theorem isPrimitiveTwoPowRoot_zero {R : Type*} [Ring R] :
    IsPrimitiveTwoPowRoot (1 : R) 0 ∧ ∀ ω : R, IsPrimitiveTwoPowRoot ω 0 → ω = 1 :=
  ⟨rfl, fun _ h => h⟩

/-- `i` is a primitive `2²`-th root of unity in `ℂ`. Catalogue: nt-def-primitive-root-of-unity-2. -/
theorem isPrimitiveTwoPowRoot_I : IsPrimitiveTwoPowRoot Complex.I 2 := by
  show Complex.I ^ 2 ^ 1 = -1
  simp

/-- In `ℤ/8`, `3` has order `2` but is not `-1`: a Mathlib primitive square root of unity that is
not a primitive `2¹`-th root in Shoup's sense. Catalogue: nt-def-primitive-root-of-unity-2. -/
theorem three_zmod_eight_not_isPrimitiveTwoPowRoot :
    IsPrimitiveRoot (3 : ZMod 8) 2 ∧ ¬ IsPrimitiveTwoPowRoot (3 : ZMod 8) 1 := by
  refine ⟨IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl hl2 => ?_, ?_⟩
  · interval_cases l; decide
  · show ¬ (3 : ZMod 8) ^ 2 ^ 0 = -1
    decide

/-- When `2 ≠ 0`, a primitive `2ⁿ`-th root in Shoup's sense has multiplicative order `2ⁿ`.
Catalogue: nt-def-primitive-root-of-unity-2. -/
theorem IsPrimitiveTwoPowRoot.isPrimitiveRoot {R : Type*} [CommRing R] {ω : R} {n : ℕ}
    (hω : IsPrimitiveTwoPowRoot ω n) (h2 : (2 : R) ≠ 0) : IsPrimitiveRoot ω (2 ^ n) := by
  cases n with
  | zero =>
    have h1 : ω = 1 := hω
    subst h1
    simp
  | succ n =>
    have hω' : ω ^ 2 ^ n = -1 := hω
    have hne : ¬ ω ^ 2 ^ n = 1 := by
      rw [hω']; intro h; apply h2; linear_combination -h
    have hfin : ω ^ 2 ^ (n + 1) = 1 := by rw [pow_succ, pow_mul, hω']; norm_num
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← orderOf_eq_prime_pow hne hfin]
    exact IsPrimitiveRoot.orderOf ω

namespace Polynomial

/-- `E_{1,ω}(a₀, a₁) = (a₀ + a₁, a₀ + a₁ ω)`: evaluation at `1` and at `ω`.
Catalogue: nt-con-discrete-fourier-transform. -/
theorem dft_one_apply {R : Type*} [CommRing R] (ω : R) (a : Fin (2 ^ 1) → R) :
    dft 1 ω a ⟨0, by norm_num⟩ = a ⟨0, by norm_num⟩ + a ⟨1, by norm_num⟩ ∧
      dft 1 ω a ⟨1, by norm_num⟩ = a ⟨0, by norm_num⟩ + a ⟨1, by norm_num⟩ * ω := by
  simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, ofCoeffVector_apply,
    eval_finsetSum, eval_monomial]
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  constructor <;> simp [Finset.sum_range_succ]

/-- For `ω` with `ω = -1` (a primitive `2¹`-th root) the FFT computes `E_{1,ω}`.
Catalogue: nt-con-fast-fourier-transform. -/
theorem fft_one_eq_dft {R : Type*} [CommRing R] {ω : R} (hω : IsPrimitiveTwoPowRoot ω 1)
    (a : Fin (2 ^ 1) → R) : fft 1 ω a = dft 1 ω a := by
  have h1 : ω = -1 := by have h : ω ^ 2 ^ 0 = -1 := hω; simpa using h
  funext ⟨k, hk⟩
  have hk2 : k < 2 := by simpa using hk
  simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, ofCoeffVector_apply,
    eval_finsetSum, eval_monomial]
  rw [Finset.sum_fin_eq_sum_range]
  interval_cases k
  · simp [fft, Finset.sum_range_succ]
  · simp [fft, Finset.sum_range_succ, h1]
    grind

/-- Degenerate `n = 0`: `E_{0,ω}` is the identity (`g = a₀` evaluated at `ω⁰ = 1`).
Catalogue: nt-con-discrete-fourier-transform. -/
theorem dft_zero {R : Type*} [CommRing R] (ω : R) (a : Fin (2 ^ 0) → R) : dft 0 ω a = a := by
  funext j
  have hj : j = ⟨0, by norm_num⟩ := Fin.ext (by have := j.2; simp at this; omega)
  subst hj
  simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, ofCoeffVector_apply,
    eval_finsetSum, eval_monomial]
  rw [Finset.sum_fin_eq_sum_range]
  simp

/-- The coordinates of the DFT: `E_{n,ω}(a)_j = ∑ᵢ aᵢ ω^{ij}`.
Catalogue: nt-con-discrete-fourier-transform. -/
theorem dft_apply {R : Type*} [CommRing R] (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R)
    (j : Fin (2 ^ n)) : dft n ω a j = ∑ i, a i * ω ^ ((i : ℕ) * j) := by
  simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, ofCoeffVector_apply,
    eval_finsetSum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm (j : ℕ)]

/-- Degenerate `n = 0`: the FFT of a one-entry vector is its DFT.
Catalogue: nt-con-fast-fourier-transform. -/
theorem fft_zero_eq_dft {R : Type*} [CommRing R] (ω : R) (a : Fin (2 ^ 0) → R) :
    fft 0 ω a = dft 0 ω a := by
  rw [dft_zero]
  rfl

/-- For `ω` with `ω² = -1` (a primitive `2²`-th root) the FFT computes `E_{2,ω}`.
Catalogue: nt-con-fast-fourier-transform. -/
theorem fft_two_eq_dft {R : Type*} [CommRing R] {ω : R} (hω : IsPrimitiveTwoPowRoot ω 2)
    (a : Fin (2 ^ 2) → R) : fft 2 ω a = dft 2 ω a := by
  have h2 : ω ^ 2 = -1 := by have h : ω ^ 2 ^ 1 = -1 := hω; simpa using h
  funext ⟨k, hk⟩
  have hk4 : k < 4 := by simpa using hk
  simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, ofCoeffVector_apply,
    eval_finsetSum, eval_monomial]
  rw [Finset.sum_fin_eq_sum_range]
  interval_cases k <;> simp [fft, Finset.sum_range_succ] <;> grind

/-- At `n = 3`, over `ℤ/17` with `ω = 2` (so `ω⁴ = -1`), the FFT of `(1, 2, …, 8)` is
`(2, 8, 14, 6, 13, 3, 12, 1)`, the values `∑ᵢ aᵢ 2^{ik}` of `E_{3,2}` (computed independently).
This is the first size at which the root handed down the recursion matters.
Catalogue: nt-con-fast-fourier-transform. -/
theorem fft_three_zmod_seventeen :
    fft 3 (2 : ZMod 17) (fun i => ((i : ℕ) : ZMod 17) + 1) = ![2, 8, 14, 6, 13, 3, 12, 1] := by
  decide +kernel

/-- With `n = 1`, `ℓ = 1`, FFT multiplication of constants is their product, for any `ω`.
Catalogue: nt-con-fft-based-polynomial-multiplication. -/
theorem fftMul_one_C {R : Type*} [CommRing R] [Invertible (2 : R)] (ω x y : R) :
    fftMul 1 ω 1 (C x) (C y) = C (x * y) := by
  have hu : 2 * ⅟(2 : R) = 1 := mul_invOf_self 2
  ext i
  simp only [fftMul, ofCoeffVector_apply, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_fin_eq_sum_range]
  rcases i with _ | i
  · simp [Finset.sum_range_succ, fft, coeff_C]
    grind
  · simp [Finset.sum_range_succ, fft, coeff_C]

/-- With `ω² = -1`, `n = 2`, `ℓ = 2`, FFT multiplication of two linear polynomials is their
product. Catalogue: nt-con-fft-based-polynomial-multiplication. -/
theorem fftMul_two_linear {R : Type*} [CommRing R] [Invertible (2 : R)] {ω : R}
    (hω : IsPrimitiveTwoPowRoot ω 2) (a₀ a₁ b₀ b₁ : R) :
    fftMul 2 ω 2 (C a₀ + C a₁ * X) (C b₀ + C b₁ * X) = (C a₀ + C a₁ * X) * (C b₀ + C b₁ * X) := by
  have h2 : ω ^ 2 = -1 := by have h : ω ^ 2 ^ 1 = -1 := hω; simpa using h
  have hu : 2 * ⅟(2 : R) = 1 := mul_invOf_self 2
  have hA : ∀ (c₀ c₁ : R) (k : ℕ) (hk : k < 2 ^ 2), fft 2 ω (fun i : Fin (2 ^ 2) =>
      if (i : ℕ) < 2 then (C c₀ + C c₁ * X).coeff i else 0) ⟨k, hk⟩ = c₀ + c₁ * ω ^ k := by
    intro c₀ c₁ k hk
    have hk4 : k < 4 := by simpa using hk
    interval_cases k <;> simp [fft, coeff_X, coeff_C] <;> grind
  have hγ : ∀ c₀ c₁ d₀ d₁ : R, fft 2 ω (fun i : Fin (2 ^ 2) =>
      if (i : ℕ) < 2 then (C c₀ + C c₁ * X).coeff i else 0) * fft 2 ω (fun i : Fin (2 ^ 2) =>
      if (i : ℕ) < 2 then (C d₀ + C d₁ * X).coeff i else 0) =
        fun j : Fin (2 ^ 2) => (c₀ + c₁ * ω ^ (j : ℕ)) * (d₀ + d₁ * ω ^ (j : ℕ)) := by
    intro c₀ c₁ d₀ d₁
    funext ⟨j, hj⟩
    simp only [Pi.mul_apply, hA]
  have hc : (⅟(2 : R)) ^ 2 • fft 2 (ω ^ (2 ^ 2 - 1))
      (fun j : Fin (2 ^ 2) => (a₀ + a₁ * ω ^ (j : ℕ)) * (b₀ + b₁ * ω ^ (j : ℕ))) =
        fun j : Fin (2 ^ 2) => if (j : ℕ) = 0 then a₀ * b₀ else
          if (j : ℕ) = 1 then a₀ * b₁ + a₁ * b₀ else if (j : ℕ) = 2 then a₁ * b₁ else 0 := by
    funext ⟨j, hj⟩
    have hj4 : j < 4 := by simpa using hj
    interval_cases j <;> simp [fft] <;> grind
  rw [linear_mul_linear]
  simp only [fftMul]
  rw [hγ, hc]
  rw [ofCoeffVector_apply]
  rw [Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

/-- Part (a) of the construction: `[X]` is a primitive `2ⁿ⁺¹`-th root of unity in
`R[X]/(X^{2ⁿ} + 1)`.
Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
theorem isPrimitiveTwoPowRoot_adjoinRoot {R : Type*} [CommRing R] (n : ℕ) :
    IsPrimitiveTwoPowRoot (AdjoinRoot.root (X ^ 2 ^ n + C 1 : R[X])) (n + 1) := by
  show _ ^ 2 ^ n = -1
  have h := AdjoinRoot.eval₂_root (X ^ 2 ^ n + C 1 : R[X])
  simp only [eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
  linear_combination h

/-- For `ℓ = 2` (so `k = 1`, `m = 2`, `n = 2`, `E = R[X]/(X² + 1)`), the manufactured-root
multiplication of two linear polynomials is their product.
Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
theorem manufacturedRootMul_two {R : Type*} [CommRing R] [Nontrivial R] [Invertible (2 : R)]
    (a₀ a₁ b₀ b₁ : R) :
    manufacturedRootMul 2 (C a₀ + C a₁ * X) (C b₀ + C b₁ * X) =
      (C a₀ + C a₁ * X) * (C b₀ + C b₁ * X) := by
  have hp : manufacturedRootMul 2 (C a₀ + C a₁ * X) (C b₀ + C b₁ * X) =
      manufacturedRootMul.go 1 2 2 (C a₀ + C a₁ * X) (C b₀ + C b₁ * X) := by
    show manufacturedRootMul.go _ _ _ _ _ = _
    congr
  let _ : Invertible (2 : AdjoinRoot (X ^ 2 + C 1 : R[X])) :=
    (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
  have hq : (X ^ 2 + C 1 : R[X]).Monic := monic_X_pow_add_C 1 (by norm_num)
  have hω : IsPrimitiveTwoPowRoot (AdjoinRoot.root (X ^ 2 + C 1 : R[X])) 2 := by
    show _ ^ 2 ^ 1 = -1
    have h := AdjoinRoot.eval₂_root (X ^ 2 + C 1 : R[X])
    simp only [eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
    linear_combination h
  have hG : ∀ c₀ c₁ : R, (kroneckerUnpack 1 (C c₀ + C c₁ * X)).map
      (AdjoinRoot.mk (X ^ 2 + C 1 : R[X])) =
        C (AdjoinRoot.of (X ^ 2 + C 1 : R[X]) c₀) + C (AdjoinRoot.of _ c₁) * X := by
    intro c₀ c₁
    have e : (C c₀ + C c₁ * X : R[X]) = monomial 0 c₀ + monomial 1 c₁ := by
      simp [C_mul_X_eq_monomial]
    rw [e, map_add]
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
    simp [← C_mul_X_eq_monomial]
  have hrep : ∀ c : R, AdjoinRoot.modByMonicHom hq (AdjoinRoot.of _ c) = C c := by
    intro c
    rw [← AdjoinRoot.mk_C, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hq]
    exact degree_lt_degree (by rw [natDegree_C, natDegree_X_pow_add_C]; norm_num)
  have hrep₂ : ∀ c d : R, AdjoinRoot.modByMonicHom hq
      (AdjoinRoot.of (X ^ 2 + C 1 : R[X]) c * AdjoinRoot.of _ d) = C c * C d := by
    intro c d
    rw [← map_mul, hrep, map_mul]
  rw [hp]
  show kroneckerSubst 1 ((fftMul 2 (AdjoinRoot.root (X ^ 2 + C 1 : R[X])) 2
      ((kroneckerUnpack 1 (C a₀ + C a₁ * X)).map (AdjoinRoot.mk (X ^ 2 + C 1)))
      ((kroneckerUnpack 1 (C b₀ + C b₁ * X)).map (AdjoinRoot.mk (X ^ 2 + C 1)))).sum
        fun i e => monomial i (AdjoinRoot.modByMonicHom hq e)) = _
  rw [hG, hG, fftMul_two_linear hω, linear_mul_linear]
  simp only [← map_mul, ← map_add]
  rw [sum_add_index _ _ _ (by simp) (by simp), sum_add_index _ _ _ (by simp) (by simp)]
  repeat rw [sum_monomial_index _ _ (by simp)]
  simp only [hrep₂, kroneckerSubst, map_add, ← C_mul_X_pow_eq_monomial, map_mul, aeval_C,
    aeval_X, Algebra.algebraMap_self, RingHom.id_apply, map_pow]
  ring

/-- For `ℓ = 1` the block length is clamped to `k = 1` (Shoup's `⌊√(1/2)⌋` is `0`), so `m = 1`,
`n = 1` and `E = R[X]/(X + 1)`; the manufactured-root multiplication of constants is their product.
Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
theorem manufacturedRootMul_one {R : Type*} [CommRing R] [Invertible (2 : R)] (a b : R) :
    manufacturedRootMul 1 (C a) (C b) = C (a * b) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hp : manufacturedRootMul 1 (C a) (C b) = manufacturedRootMul.go 1 1 1 (C a) (C b) := by
    show manufacturedRootMul.go _ _ _ _ _ = _
    congr
  let _ : Invertible (2 : AdjoinRoot (X ^ 1 + C 1 : R[X])) :=
    (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
  have hq : (X ^ 1 + C 1 : R[X]).Monic := monic_X_pow_add_C 1 (by norm_num)
  have hG : ∀ c : R, (kroneckerUnpack 1 (C c)).map (AdjoinRoot.mk (X ^ 1 + C 1 : R[X])) =
      C (AdjoinRoot.of (X ^ 1 + C 1 : R[X]) c) := by
    intro c
    rw [show (C c : R[X]) = monomial 0 c from (monomial_zero_left (a := c)).symm]
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
    simp
  have hrep : ∀ c : R, AdjoinRoot.modByMonicHom hq (AdjoinRoot.of _ c) = C c := by
    intro c
    rw [← AdjoinRoot.mk_C, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hq]
    exact degree_lt_degree (by rw [natDegree_C, natDegree_X_pow_add_C]; norm_num)
  rw [hp]
  show kroneckerSubst 1 ((fftMul 1 (AdjoinRoot.root (X ^ 1 + C 1 : R[X])) 1
      ((kroneckerUnpack 1 (C a)).map (AdjoinRoot.mk (X ^ 1 + C 1)))
      ((kroneckerUnpack 1 (C b)).map (AdjoinRoot.mk (X ^ 1 + C 1)))).sum
        fun i e => monomial i (AdjoinRoot.modByMonicHom hq e)) = _
  rw [hG, hG, fftMul_one_C, ← map_mul, sum_C_index (by simp), hrep]
  simp [kroneckerSubst]

end Polynomial

namespace Polynomial

/-- `len 0 = 1` over `ℤ`; `len = natDegree` (Shoup's `deg`, without the `+ 1`) gives `0`.
Catalogue: nt-def-length-of-a-polynomial-len-g. -/
theorem len_zero_int : len (0 : ℤ[X]) = 1 :=
  len_zero_eq_one

/-- The coefficient vector of `X` starts with the constant term `0`; a vector listed from the
leading coefficient down starts with `1`.
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
theorem coeffVector_X_zero :
    ∀ i : Fin (len (X : ℤ[X])), (i : ℕ) = 0 → coeffVector (X : ℤ[X]) i = 0 := by
  intro i hi
  show (X : ℤ[X]).coeff i = 0
  rw [hi, coeff_X_zero]

/-- Block reading with blocks of length `2` sends `X` to the constant `X` (block `0`); swapping
quotient and remainder sends it to `Y`. Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpack_two_X : kroneckerUnpack 2 (X : ℤ[X]) = C X := by
  rw [← monomial_one_one_eq_X]
  simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [sum_monomial_index _ _ (by simp)]
  simp

/-- `5 = 1 + 1·4` in base `2² = 4` decodes to `1 + X`; binary digits `(1, 0, 1)` would give
`1 + X²`. Catalogue: nt-con-kronecker-substitution. -/
theorem kroneckerUnpackInt_two_five : kroneckerUnpackInt 2 5 = 1 + X := by
  have hd : Nat.digits 4 5 = [1, 1] := by norm_num [Nat.digits_def']
  rw [kroneckerUnpackInt, show (2 : ℕ) ^ 2 = 4 by norm_num, hd, ofCoeffVector_apply,
    Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

/-- `1` is a primitive `2⁰`-th root in `ℤ`; reading `n = 0` as `ω^{2^{0-1}} = -1` fails it.
Catalogue: nt-def-primitive-root-of-unity-2. -/
theorem isPrimitiveTwoPowRoot_one_int : IsPrimitiveTwoPowRoot (1 : ℤ) 0 :=
  isPrimitiveTwoPowRoot_zero.1

/-- `E_{1,3}(1, 1)₀ = g(1) = 2`; evaluating at `ω^{j+1}` gives `g(3) = 4`.
Catalogue: nt-con-discrete-fourier-transform. -/
theorem dft_one_three_int :
    ∀ j : Fin (2 ^ 1), (j : ℕ) = 0 → dft 1 (3 : ℤ) (fun _ => 1) j = 2 := by
  intro j hj
  rw [dft_apply, hj]
  simp

/-- FFT multiplication over `ℂ` with `ω = i` computes `X · 1 = X`. Inverting with `FFT(n, ω)`
instead of `FFT(n, ω⁻¹)` moves the product to `X³`, cut off, so the result is `0`; omitting `2^{-n}`
gives `4X`. Catalogue: nt-con-fft-based-polynomial-multiplication. -/
theorem fftMul_two_I_X_one : fftMul 2 Complex.I 2 (X : ℂ[X]) 1 = X := by
  have h := fftMul_two_linear isPrimitiveTwoPowRoot_I 0 1 1 0
  simpa using h

/-- The manufactured-root multiplication over `ℚ` computes `X · X = X²`. In the cyclic ring
`R[X]/(X² - 1)`, or with an FFT of size `2¹` (`n` least with `m ≤ 2ⁿ`), it returns `1`.
Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
theorem manufacturedRootMul_two_X_X : manufacturedRootMul 2 (X : ℚ[X]) X = X ^ 2 := by
  have h := manufacturedRootMul_two (R := ℚ) 0 1 0 1
  simpa [sq] using h

end Polynomial
