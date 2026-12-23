/-
Tests for the exponential and the q-exponential in the h-adic topology.
-/
import Canon.Hadic.Exp
import Canon.Lemmas.Hadic.Exp
import Canon.QuantumGroup.QExponential
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.Uh
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RMatrix.QExpInverse
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Hadic.exp` and `Hadic.qExp`

* the values at `0`, the `q`-exponential of a matrix of square zero, and agreement with
  `QuantumGroup.qExponential` on nilpotent elements, and on multiples of `h` in every separated
  topology in which `hⁿ A` becomes arbitrarily small;
* for a nilpotent `x` the `q`-exponential is the finite sum `∑ x ^ m / (m)_p!` in every algebra,
  separated or not, with the numbers `(m)_p!` inverted in the algebra: `1 + x` when `x ^ 2 = 0`
  and `1 + x + x ^ 2 / (1 + p)` when `x ^ 3 = 0`;
* an algebra over a commutative ring `K` without topology is an algebra over `K⟦X⟧` on which `X`
  acts by `0`: there the `q`-exponential of a nilpotent element at a scalar base is the finite
  sum, as for the factor `1 + c • E ⊗ F` of the R-matrix of the vector representation of
  quantum `𝔰𝔩₂`;
* for a nilpotent `x` the exponential is Mathlib's exponential of nilpotent elements, in every
  algebra, separated or not;
* for a multiple of `h` in a complete algebra the exponential is Mathlib's exponential of topological
  algebras, in every separated ring topology in which `hⁿ A` becomes arbitrarily small;
* the `q`-exponential is the sum of its series, and the series converges to it in a separated and
  complete algebra when `x` is a multiple of `h`;
* in a completed tensor product the `q`-exponential at the base `v⁻²` of `(v - v⁻¹) • a ⊗̂ b` is
  the series `∑ v^(m(m-1)) (v - v⁻¹)^m (m)_{v⁻²}! • a^(m) ⊗̂ b^(m)` in divided powers;
* when the numbers `(m)_p!` are units of `k⟦X⟧`, as at a base with constant coefficient `1` over
  a `ℚ`-algebra, the terms are the multiples `(1 / (m)_p!) • x ^ m` by scalars;
* the exponential turns sums of commuting multiples of `h` into products, so that `exp (h y)`
  is invertible with inverse `exp (-h y)`; for two matrix units that do not commute it does not;
* the `q`-exponentials at the bases `P` and `P⁻¹` of `x` and `-x` are inverse to each other;
* in the power series ring itself, `exp X` is the exponential power series of Mathlib, the
  exponential of a series without constant term is the substitution in that power series, so
  that `exp (h t)` is the parameter `q = e^{t h}` of the `h`-adic quantum group, and the
  `q`-exponential of `X` at a constant base has the coefficients `1 / (m)_c!`, with numerical
  values;
* the numbers `(m)_p!` are inverted in the algebra and not in the ring of scalars: over `ℤ⟦X⟧`,
  where the factorials are not units, the `q`-exponential of the variable of `ℚ⟦X⟧` at the base
  `1` is the exponential power series;
* the exponential of a diagonal matrix is computed entrywise;
* at the base `1` the `q`-exponential is the exponential;
* at the base `v⁻²` the `q`-exponential is the series `∑ v^(m(m-1)/2) x^m / [m]_v!` in the
  balanced quantum factorials;
* at the base `-1` the number `(2)_p` vanishes and the `q`-exponential of every `x` is `1 + x`,
  in every algebra;
* the exponential of `1` in `ℚ⟦X⟧` is a series without a sum, so its value is `0`, and so is the
  `q`-exponential of `1` at the base `1`.
-/

namespace Hadic

namespace ExpSanity

open PowerSeries

section General

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The exponential of `0` is `1`, in every algebra, separated or not. -/
theorem exp_zero [Algebra ℚ k] : exp k (0 : A) = 1 :=
  Hadic.exp_zero k

/-- **Agreement with Mathlib.** The exponential of a nilpotent element is Mathlib's exponential of
nilpotent elements, in every algebra, separated or not. -/
theorem exp_eq_isNilpotent_exp [Algebra ℚ k] [hA : Module ℚ A] {x : A} (hx : IsNilpotent x) :
    exp k x = IsNilpotent.exp x := by
  obtain ⟨N, hN⟩ := hx
  have h : hA = Module.compHom A ((C : k →+* k⟦X⟧).comp (algebraMap ℚ k)) := Subsingleton.elim _ _
  rw [exp_eq_sum_range k hN, IsNilpotent.exp_eq_sum hN]
  subst h
  rfl

/-- The `q`-exponential of `0` is `1` at every base, in every algebra. -/
theorem qExp_zero (p : k⟦X⟧) : qExp k p (0 : A) = 1 :=
  Hadic.qExp_zero k p

/-- The `q`-exponential of the nilpotent matrix with one entry `1` above the diagonal is the
unipotent matrix `1 + x`, at every base. -/
theorem qExp_nilpotent (p : k⟦X⟧) :
    qExp k p (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) = !![1, 1; 0, 1] := by
  have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]
  rw [qExp_of_sq_eq_zero k p h0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For a nilpotent element `x`, with `x ^ N = 0`, the `q`-exponential is the finite sum
`∑_{m < N} x ^ m / (m)_p!` in every algebra over `k⟦X⟧`, separated or not: no topology enters,
and each number `(m)_p!` is inverted in the algebra. -/
theorem qExp_of_pow_eq_zero (p : k⟦X⟧) {x : A} {N : ℕ} (hx : x ^ N = 0) :
    qExp k p x = ∑ m ∈ Finset.range N,
      Ring.inverse (algebraMap k⟦X⟧ A
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) * x ^ m :=
  qExp_eq_sum_range k p N fun _ hm => qExpTerm_eq_zero_of_pow_eq_zero k p hx hm

/-- For a nilpotent element the `q`-exponential agrees with `QuantumGroup.qExponential`, the
`q`-exponential of topological algebras, in every topology on the algebra. -/
theorem qExp_eq_qExponential_of_pow_eq_zero [TopologicalSpace A] (p : k⟦X⟧) {x : A} {N : ℕ}
    (hx : x ^ N = 0) : qExp k p x = QuantumGroup.qExponential p x := by
  rw [qExp_of_pow_eq_zero k p hx]
  refine (tsum_eq_sum fun m hm => ?_).symm
  rw [pow_eq_zero_of_le (by simpa using hm) hx, mul_zero]

/-- The `q`-exponential of an element of square zero is `1 + x`, in every algebra. -/
theorem qExp_of_sq_eq_zero (p : k⟦X⟧) {x : A} (hx : x ^ 2 = 0) : qExp k p x = 1 + x :=
  Hadic.qExp_of_sq_eq_zero k p hx

/-- The `q`-exponential of an element of cube zero is `1 + x + x ^ 2 / (2)_p`, in every algebra:
the number `(2)_p = 1 + p` is inverted in the algebra. -/
theorem qExp_of_pow_three_eq_zero (p : k⟦X⟧) {x : A} (hx : x ^ 3 = 0) :
    qExp k p x = 1 + x + Ring.inverse (algebraMap k⟦X⟧ A (1 + p)) * x ^ 2 :=
  Hadic.qExp_of_pow_three_eq_zero k p hx

/-- At the base `-1` the number `(2)_p = 1 + p` vanishes, so every term from `x ^ 2` on is `0`
and the `q`-exponential of every element `x` of every algebra is `1 + x`, whether `x` is
nilpotent or not and whether the algebra is separated or not. -/
theorem qExp_neg_one (x : A) : qExp k (C (-1)) x = 1 + x := by
  rw [qExp_eq_sum_range k _ 2 fun m hm => ?_]
  · simp [qExpTerm, Finset.sum_range_succ]
  · have h0 : (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (C (-1) : k⟦X⟧) ^ l) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 1 < m)) ?_
      simp [Finset.sum_range_succ]
    rw [qExpTerm, h0, map_zero, Ring.inverse_zero, zero_mul]

/-- The `q`-exponential is the sum of the series `∑ x ^ m / (m)_p!` in the `h`-adic topology,
whether finitely many terms differ from `0` or not. -/
theorem qExp_eq_tsum (p : k⟦X⟧) (x : A) :
    qExp k p x = tsum k fun m : ℕ =>
      Ring.inverse (algebraMap k⟦X⟧ A
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) * x ^ m :=
  Hadic.qExp_eq_tsum k p x

/-- In a separated and complete algebra the series `∑ x ^ m / (m)_p!` of a multiple `x = h y`
of `h` converges, and the `q`-exponential is its sum. -/
theorem hasSum_qExp_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (p : k⟦X⟧) (y : A) :
    HasSum k (fun m : ℕ => Ring.inverse (algebraMap k⟦X⟧ A
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) * ((X : k⟦X⟧) • y) ^ m)
      (qExp k p ((X : k⟦X⟧) • y)) :=
  hasSum_qExp k p ⟨y, rfl⟩

/-- In a complete algebra the `h`-adic `q`-exponential of a multiple of `h` is the
`q`-exponential of topological algebras, `QuantumGroup.qExponential`, in every separated group
topology in which the submodules `hⁿ A` become arbitrarily small: the `h`-adic topology and
every coarser one, as the topology of a completion with respect to a further filtration. -/
theorem qExp_eq_qExponential_of_isAdicComplete [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]
    (hA : ∀ U ∈ nhds (0 : A), ∃ n : ℕ, ∀ z : A, (X ^ n : k⟦X⟧) • z ∈ U) (p : k⟦X⟧) (y : A) :
    qExp k p ((X : k⟦X⟧) • y) = QuantumGroup.qExponential p ((X : k⟦X⟧) • y) := by
  suffices h : _root_.HasSum (qExpTerm k p ((X : k⟦X⟧) • y)) (qExp k p ((X : k⟦X⟧) • y)) from
    h.tsum_eq.symm
  refine Filter.tendsto_atTop'.2 fun U hU => ?_
  obtain ⟨n, hn⟩ := hA ((fun z => qExp k p ((X : k⟦X⟧) • y) - z) ⁻¹' U)
    ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU))
  obtain ⟨F, hF⟩ := hasSum_qExp_smul k p y n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨z, hz⟩ := hF G hG
  have h := hn z
  rw [← hz, Set.mem_preimage, sub_sub_cancel] at h
  exact h

/-- Over a `ℚ`-algebra, at a base `p` with constant coefficient `1`, such as the bases
`q_β⁻² = e^{-h (β|β)}` of the universal R-matrix, the numbers `(m)_p!` are units of `k⟦X⟧` and
the `q`-exponential is the sum of the series of the multiples `(1 / (m)_p!) • x ^ m` by scalars. -/
theorem qExp_eq_tsum_smul_of_constantCoeff [Algebra ℚ k] {p : k⟦X⟧} (hp : constantCoeff p = 1)
    (x : A) :
    qExp k p x = tsum k fun m : ℕ =>
      Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l) • x ^ m :=
  qExp_eq_tsum_smul k p (isUnit_prod_sum_range_pow hp) x

/-- An algebra map between complete algebras commutes with the `q`-exponential of a multiple
of `h`, at a base whose numbers `(m)_p!` are units of `k⟦X⟧`. -/
theorem map_qExp_smul {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (φ : A →ₐ[k⟦X⟧] B) (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) (y : A) :
    φ (qExp k p ((X : k⟦X⟧) • y)) = qExp k p ((X : k⟦X⟧) • φ y) := by
  rw [map_qExp k φ p hp ⟨y, rfl⟩, map_smul]

/-- At the base `1` the numbers `(m)_1!` are the factorials, and the `q`-exponential is the
exponential, in every algebra. -/
theorem qExp_one [Algebra ℚ k] (x : A) : qExp k 1 x = exp k x := by
  have h1 : ∀ m : ℕ, (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (1 : k⟦X⟧) ^ l) =
      ((m.factorial : ℕ) : k⟦X⟧) := fun m => by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  have h2 : ∀ m : ℕ, ((m.factorial : ℕ) : k⟦X⟧) * C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) = 1 :=
    fun m => by
      rw [← map_natCast (C : k →+* k⟦X⟧), ← map_natCast (algebraMap ℚ k), ← map_mul, ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), map_one, map_one]
  rw [qExp_eq_tsum_smul k 1 fun m => by rw [h1]; exact IsUnit.of_mul_eq_one _ (h2 m)]
  unfold exp
  congr 1
  funext m
  congr 1
  rw [h1]
  exact (Ring.inverse_unit (Units.mkOfMulEqOne _ _ (h2 m))).trans rfl

/-- **Agreement with Mathlib.** In a complete algebra the exponential of a multiple of `h` is
Mathlib's exponential of topological algebras, in every separated ring topology in which the
submodules `hⁿ A` become arbitrarily small. -/
theorem exp_smul_eq_normedSpace_exp [Algebra ℚ k] [Algebra ℚ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] (hA : ∀ U ∈ nhds (0 : A), ∃ n : ℕ, ∀ z : A, (X ^ n : k⟦X⟧) • z ∈ U) (y : A) :
    exp k ((X : k⟦X⟧) • y) = NormedSpace.exp ((X : k⟦X⟧) • y) := by
  rw [← qExp_one, qExp_eq_qExponential_of_isAdicComplete k hA, NormedSpace.exp_eq_tsum_rat]
  refine tsum_congr fun m => ?_
  have h : (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (1 : k⟦X⟧) ^ l) = m.factorial := by
    simp [← Finset.prod_range_add_one_eq_factorial]
  have h0 : (m.factorial : A) * algebraMap ℚ A (m.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), map_one]
  have hm : IsUnit (m.factorial : A) := by
    rw [← map_natCast (algebraMap ℚ A)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 m.factorial_ne_zero)).map (algebraMap ℚ A)
  rw [h, map_natCast, Algebra.smul_def (m.factorial : ℚ)⁻¹, ← hm.mul_right_inj, ← mul_assoc,
    ← mul_assoc, Ring.mul_inverse_cancel _ hm, h0]

/-- At the base `v⁻²`, for a unit `v` of `k⟦X⟧` whose balanced quantum factorials `[m]_v!` are
units, the `q`-exponential is the series `∑ v^(m(m-1)/2) x^m / [m]_v!`: the numbers `(m)_p!` at
`p = v⁻²` are `v^(-m(m-1)/2) [m]_v!`. -/
theorem qExp_inv_sq (v : k⟦X⟧ˣ)
    (hv : ∀ m : ℕ, IsUnit (QuantumGroup.qFactorial v m)) (x : A) :
    qExp k (((v ^ (-2 : ℤ) : k⟦X⟧ˣ)) : k⟦X⟧) x =
      tsum k fun m : ℕ =>
        ((((v ^ (m.choose 2) : k⟦X⟧ˣ)) : k⟦X⟧) *
          Ring.inverse (QuantumGroup.qFactorial v m)) • x ^ m := by
  rw [qExp_eq_tsum_smul k _ (isUnit_prod_sum_range_zpow_neg_two k hv)]
  congr 1
  funext m
  congr 1
  rw [QuantumGroup.qFactorial_eq_pow_choose_mul_prod, Ring.mul_inverse_rev, Ring.inverse_unit,
    mul_comm (Ring.inverse _), ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul]

/-- **The series of the source.**  In a completed tensor product, for a unit `v` of `k⟦X⟧` whose
quantum factorials are units and whose difference `v - v⁻¹` is a multiple of `h`, such as
`v = q_β = e^{h (β|β)/2}` over a `ℚ`-algebra, the `q`-exponential at the base `v⁻²` of
`(v - v⁻¹) • a ⊗̂ b` is the sum of the series
`∑_m v^(m (m - 1)) (v - v⁻¹)^m (m)_{v⁻²}! • a^(m) ⊗̂ b^(m)` in the divided powers
`a^(m) = a^m / [m]_v!`: Lyubashenko's formula (4.1.5) when `a` and `b` are the root vectors
`E_β` and `F_β`. -/
theorem hasSum_dividedPower_tmul {B : Type*} [Ring B] [Algebra k⟦X⟧ B] (v : k⟦X⟧ˣ)
    (hv : ∀ m : ℕ, IsUnit (QuantumGroup.qFactorial v m))
    (hc : ∃ c : k⟦X⟧, (v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = X * c) (a : A) (b : B) :
    HasSum k
      (fun m : ℕ =>
        (((v ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) *
            ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
          tmul k (QuantumGroup.dividedPowerB v a m) (QuantumGroup.dividedPowerB v b m))
      (qExp k ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        (((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • tmul k a b)) :=
  hasSum_dividedPower_tmul_qExp k v hv hc a b

/-- The `q`-exponentials at the bases `P` and `P⁻¹` of `h y` and `-h y` are inverse to each
other in a separated and complete algebra, for a unit `P` of `k⟦X⟧` whose numbers
`(n)_P = 1 + P + ⋯ + P^(n-1)`, `n ≥ 1`, are units. -/
theorem qExp_smul_mul_qExp_inv_smul_neg [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (P : k⟦X⟧ˣ) (hP : ∀ n : ℕ, IsUnit (∑ l ∈ Finset.range (n + 1), (P : k⟦X⟧) ^ l)) (y : A) :
    qExp k (P : k⟦X⟧) ((X : k⟦X⟧) • y) *
      qExp k ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) (-((X : k⟦X⟧) • y)) = 1 :=
  qExp_mul_qExp_inv_neg k P hP ⟨y, rfl⟩

end General

section PlainAlgebra

open Kronecker

variable (K : Type*) [CommRing K] (B : Type*) [Ring B] [Algebra K B]

/-- An algebra `B` over a commutative ring `K`, without any topology, as an algebra over `K⟦X⟧`
on which the variable acts by `0`: a power series acts through its constant coefficient. -/
noncomputable abbrev algebraConstantCoeff : Algebra K⟦X⟧ B :=
  ((algebraMap K B).comp (constantCoeff (R := K))).toAlgebra' fun c x =>
    Algebra.commutes (constantCoeff c) x

attribute [local instance] algebraConstantCoeff

variable {B}

/-- **Algebras without topology.**  In an algebra `B` over a commutative ring `K`, regarded as
an algebra over `K⟦X⟧` on which `X` acts by `0`, the `q`-exponential of a nilpotent element `x`
at a scalar base `t` of `K` is the finite sum `∑_{m < N} x ^ m / (m)_t!`, the numbers `(m)_t!`
of `K` being inverted in `B`. -/
theorem qExp_C_of_pow_eq_zero (t : K) {x : B} {N : ℕ} (hx : x ^ N = 0) :
    qExp K (C t) x = ∑ m ∈ Finset.range N,
      Ring.inverse (algebraMap K B
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)) * x ^ m := by
  rw [qExp_of_pow_eq_zero K (C t) hx]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  simp only [← map_pow, ← map_sum, ← map_prod]
  exact congrArg (algebraMap K B) (constantCoeff_C _)

/-- The `q`-exponential of the vector representation of quantum `𝔰𝔩₂`: for the matrix units
`E = E₂₁` and `F = E₁₂` over a commutative ring `K` the tensor `E ⊗ F` has square zero, so at
every base `t` of `K` the `q`-exponential of `c • E ⊗ F` is `1 + c • E ⊗ F`; with
`c = t^(1/2) - t^(-1/2)`-type scalars this is the factor of the R-matrix of the vector
representation. -/
theorem qExp_smul_kronecker (t c : K) :
    qExp K (C t) (c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K))) =
      1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K)) := by
  refine qExp_of_sq_eq_zero K (C t) ?_
  have h0 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 0; 1, 0] = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [smul_pow, pow_two (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, h0, Matrix.zero_kronecker,
    smul_zero]

end PlainAlgebra

section Additivity

variable (k : Type*) [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The exponential turns the sum of two commuting multiples of `h` into a product, in a
separated and complete algebra. -/
theorem exp_smul_add {y z : A} (hyz : Commute y z) :
    exp k ((X : k⟦X⟧) • (y + z)) = exp k ((X : k⟦X⟧) • y) * exp k ((X : k⟦X⟧) • z) :=
  Hadic.exp_smul_add k hyz

/-- The exponential of a multiple of `h` is invertible: its inverse is the exponential of the
opposite element. -/
theorem exp_smul_mul_exp_smul_neg (y : A) :
    exp k ((X : k⟦X⟧) • y) * exp k ((X : k⟦X⟧) • -y) = 1 := by
  rw [← Hadic.exp_smul_add k (Commute.neg_right (Commute.refl y)), add_neg_cancel, smul_zero,
    Hadic.exp_zero]

/-- Without commutation the exponential of a sum is not the product of the exponentials: for
the matrix units `e = E₁₂` and `f = E₂₁` over `ℚ⟦X⟧` the products `exp (h e) * exp (h f)` and
`exp (h f) * exp (h e)` differ, the first having `1 + h²` and the second `1` as first diagonal
entry, while `e + f = f + e`. -/
theorem not_forall_exp_smul_add :
    ¬ ∀ y z : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧,
      exp ℚ ((X : ℚ⟦X⟧) • (y + z)) = exp ℚ ((X : ℚ⟦X⟧) • y) * exp ℚ ((X : ℚ⟦X⟧) • z) := by
  intro h
  have hE : exp ℚ ((X : ℚ⟦X⟧) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) =
      !![1, X; 0, 1] := by
    have h0 : ((X : ℚ⟦X⟧) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
    rw [← qExp_one, qExp_of_sq_eq_zero ℚ 1 h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hF : exp ℚ ((X : ℚ⟦X⟧) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) =
      !![1, 0; X, 1] := by
    have h0 : ((X : ℚ⟦X⟧) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
    rw [← qExp_one, qExp_of_sq_eq_zero ℚ 1 h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 := h !![0, 1; 0, 0] !![0, 0; 1, 0]
  have h2 := h !![0, 0; 1, 0] !![0, 1; 0, 0]
  rw [add_comm, h1, hE, hF] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] at h3
  have h4 := congrArg (coeff 2) h3
  simp [coeff_X_pow, ← pow_two, coeff_one] at h4

end Additivity

section PowerSeriesRing

variable (k : Type*) [CommRing k]

/-- In the power series ring, the exponential of the variable is the exponential power
series of Mathlib. -/
theorem exp_X [Algebra ℚ k] : exp k (X : k⟦X⟧) = PowerSeries.exp k := by
  rw [exp, tsum_C_smul_X_pow]
  ext n
  simp [PowerSeries.exp, one_div]

/-- In the power series ring over a `k`-algebra `k'`, the `q`-exponential of the variable at a
constant base `c` of `k` is the power series with coefficients `1 / (m)_c!`, the numbers
`(m)_c!` being inverted in `k'`. -/
theorem qExp_C_X (k' : Type*) [CommRing k'] [Algebra k k'] (c : k) :
    qExp k (C c) (X : k'⟦X⟧) = PowerSeries.mk fun m =>
      Ring.inverse (algebraMap k k'
        (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), c ^ l)) := by
  have := isHausdorff_powerSeries_of_algebra k k'
  rw [Hadic.qExp_eq_tsum]
  unfold qExpTerm
  simp only [← map_pow, ← map_sum, ← map_prod]
  exact tsum_eq_of_hasSum k (hasSum_ringInverse_algebraMap_C_mul_X_pow k k' _)

/-- In the power series ring, the exponential of `h t` is the parameter `q = e^{t h}` of the
`h`-adic quantum group. -/
theorem exp_X_mul [Algebra ℚ k] (t : k⟦X⟧) :
    exp k ((X : k⟦X⟧) * t) = ((QuantumGroup.UhB.q k t : k⟦X⟧ˣ) : k⟦X⟧) :=
  exp_eq_subst k (by simp)

/-- The exponential of the diagonal matrix with entries `X` and `-X` is the diagonal matrix
with entries `e^X` and `e^{-X}`, the exponential power series and its inverse. -/
theorem exp_diagonal_X_neg_X [Algebra ℚ k] :
    exp k (Matrix.diagonal ![(X : k⟦X⟧), -X]) =
      Matrix.diagonal ![PowerSeries.exp k, evalNegHom (PowerSeries.exp k)] := by
  rw [exp_diagonal k (d := ![(X : k⟦X⟧), -X]) fun i => by fin_cases i <;> simp]
  congr 1
  funext i
  fin_cases i
  · simp
  · change (PowerSeries.exp k).subst (-X : k⟦X⟧) = evalNegHom (PowerSeries.exp k)
    rw [evalNegHom, rescale_eq_subst]
    simp

end PowerSeriesRing

section Numeric

/-- The coefficient of `X ^ 3` in `exp X` is `1 / 3!`. -/
theorem coeff_three_exp_X : coeff 3 (exp ℚ (X : ℚ⟦X⟧)) = 1 / 6 := by
  rw [exp, tsum_C_smul_X_pow, coeff_mk]
  norm_num [Nat.factorial]

/-- The coefficient of `X ^ 2` in the `q`-exponential at the base `2` is
`1 / ((1)_2 (2)_2) = 1 / 3`. -/
theorem coeff_two_qExp_two : coeff 2 (qExp ℚ (C 2) (X : ℚ⟦X⟧)) = 1 / 3 := by
  rw [show qExp ℚ (C 2) (X : ℚ⟦X⟧) = _ from qExp_C_X ℚ ℚ 2, coeff_mk]
  norm_num [Finset.prod_range_succ, Finset.sum_range_succ, Ring.inverse_eq_inv']

/-- The coefficient of `X ^ 3` in the `q`-exponential at the base `2` is
`1 / ((1)_2 (2)_2 (3)_2) = 1 / 21`. -/
theorem coeff_three_qExp_two : coeff 3 (qExp ℚ (C 2) (X : ℚ⟦X⟧)) = 1 / 21 := by
  rw [show qExp ℚ (C 2) (X : ℚ⟦X⟧) = _ from qExp_C_X ℚ ℚ 2, coeff_mk]
  norm_num [Finset.prod_range_succ, Finset.sum_range_succ, Ring.inverse_eq_inv']

/-- At the base `-1` the number `(2)_p` vanishes: the terms of the `q`-exponential from
`x ^ 2` on are `0`, and the `q`-exponential of `X` is `1 + X`. -/
theorem qExp_neg_one_X : qExp ℚ (C (-1)) (X : ℚ⟦X⟧) = 1 + X := by
  rw [show qExp ℚ (C (-1)) (X : ℚ⟦X⟧) = _ from qExp_C_X ℚ ℚ (-1)]
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have h0 : (∏ j ∈ Finset.range (n + 2), ∑ l ∈ Finset.range (j + 1), (-1 : ℚ) ^ l) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 1 < n + 2)) ?_
      norm_num [Finset.sum_range_succ]
    rw [coeff_mk, h0]
    simp [coeff_X, coeff_one]

/-- The numbers `(m)_p!` are inverted in the algebra, not in the ring of scalars.  Over `k = ℤ`
at the base `1` they are the factorials `m!`, which are not units of `ℤ⟦X⟧` for `m ≥ 2` but are
units of the algebra `ℚ⟦X⟧`: the `q`-exponential of the variable of `ℚ⟦X⟧` is the exponential
power series. -/
theorem qExp_int_one_X : qExp ℤ 1 (X : ℚ⟦X⟧) = PowerSeries.exp ℚ := by
  have h := qExp_C_X ℤ ℚ 1
  rw [map_one] at h
  rw [h]
  ext m
  have h1 : (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (1 : ℤ) ^ l) =
      ((m.factorial : ℕ) : ℤ) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [coeff_mk, coeff_exp, h1]
  simp [Ring.inverse_eq_inv']

/-- The coefficient of `X ^ 2` in the `q`-exponential over `ℤ⟦X⟧` of the variable of `ℚ⟦X⟧` at
the base `1` is `1 / 2`, although `2` is not invertible in `ℤ⟦X⟧`. -/
theorem coeff_two_qExp_int_one_X : coeff 2 (qExp ℤ 1 (X : ℚ⟦X⟧)) = 1 / 2 := by
  rw [qExp_int_one_X, coeff_exp]
  norm_num [Nat.factorial]

/-- The series `∑ 1 / m!` does not converge in the `h`-adic topology of `ℚ⟦X⟧`, so the
exponential of `1` is `0` by convention. -/
theorem exp_one_eq_zero : exp ℚ (1 : ℚ⟦X⟧) = 0 := by
  refine tsum_eq_zero_of_forall_not_hasSum ℚ fun s hs => ?_
  have hfin := (hs.isZeroConvergent ℚ) 1
  refine Set.infinite_univ (hfin.subset fun m _ => ?_)
  rintro ⟨y, hy⟩
  have h0 := congrArg (coeff 0) hy
  simp [coeff_C] at h0
  exact Nat.factorial_ne_zero m h0

/-- The series `∑ 1 / (m)_1!` of the `q`-exponential of `1` at the base `1` has infinitely many
terms other than `0` and does not converge in the `h`-adic topology of `ℚ⟦X⟧`, so the value is
`0` by convention. -/
theorem qExp_one_one_eq_zero : qExp ℚ 1 (1 : ℚ⟦X⟧) = 0 := by
  rw [qExp_one, exp_one_eq_zero]

end Numeric

end ExpSanity

end Hadic
