/-
Lattices over the local ring of rational functions regular at zero: independence modulo `q`,
orthogonal families, quantum binomial coefficients.
-/
import Canon.Lemmas.Crystal.Loop.LocalRing
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Module.Rat

/-!
# Lattices over `A₀`

Complements to `Canon.Lemmas.Crystal.Loop.LocalRing` on the ring `A₀ = Crystal.regularAtZero`
and on `A₀`-submodules `L` of vector spaces over `ℚ(q)`, for the proof of Kashiwara's theorem on
crystal bases.

* The rational functions with value `1` at `q = 0` are the elements of `1 + q A₀`; they form a
  group (`Crystal.evalZero_mul_eq_one`, `Crystal.evalZero_inv_eq_one`).
* `Crystal.exists_X_zpow_mul_mem_regularAtZero`: a finite family of rational functions, not all
  zero, can be multiplied by a power of `q` so that all its members are regular at `0` and one of
  them is invertible in `A₀`.
* `Crystal.linearIndependent_of_linearIndependent_mk`: vectors of `L` whose classes modulo `q L`
  are linearly independent over `ℚ` are linearly independent over `ℚ(q)`.
* `Crystal.sub_mem_X_smul_span_of_bilin_self`: for pairwise orthogonal vectors `t j` with norms
  in `1 + q A₀`, a combination `x` of them such that `(x, x)` and the coefficient of `t j₀` are
  in `1 + q A₀` is congruent to `t j₀` modulo `q` times the `A₀`-span of the `t j`.
* `Crystal.evalZero_pow_mul_qBinomial`: `v ^ (k (n - k)) [n choose k]_v` lies in `1 + q A₀` for
  `v` in `q A₀`.
-/

namespace Crystal

open Polynomial

/-!
## The group `1 + q A₀`
-/

/-- A rational function with nonzero value at `0` is regular at `0`. -/
theorem mem_regularAtZero_of_evalZero_ne_zero {x : RatFunc ℚ} (h : evalZero x ≠ 0) :
    x ∈ regularAtZero := by
  by_contra hx
  exact h (dif_neg hx)

/-- A rational function with value `1` at `0` is regular at `0`. -/
theorem mem_regularAtZero_of_evalZero_eq_one {x : RatFunc ℚ} (h : evalZero x = 1) :
    x ∈ regularAtZero :=
  mem_regularAtZero_of_evalZero_ne_zero (by rw [h]; exact one_ne_zero)

/-- The value at `0` of the inverse of a rational function with nonzero value at `0`. -/
theorem evalZero_inv {x : RatFunc ℚ} (h : evalZero x ≠ 0) : evalZero x⁻¹ = (evalZero x)⁻¹ := by
  have hx := mem_regularAtZero_of_evalZero_ne_zero h
  have hu := (isRegularUnit_iff_evalZero_ne_zero hx).mpr h
  have h1 := evalZero_mul hx hu.inv_mem
  rw [mul_inv_cancel₀ hu.ne_zero, evalZero_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- The functions with value `1` at `0`, the elements of `1 + q A₀`, are stable under
products. -/
theorem evalZero_mul_eq_one {x y : RatFunc ℚ} (hx : evalZero x = 1) (hy : evalZero y = 1) :
    evalZero (x * y) = 1 := by
  rw [evalZero_mul (mem_regularAtZero_of_evalZero_eq_one hx)
    (mem_regularAtZero_of_evalZero_eq_one hy), hx, hy, mul_one]

/-- The functions with value `1` at `0`, the elements of `1 + q A₀`, are stable under
inverses. -/
theorem evalZero_inv_eq_one {x : RatFunc ℚ} (hx : evalZero x = 1) : evalZero x⁻¹ = 1 := by
  rw [evalZero_inv (by rw [hx]; exact one_ne_zero), hx, inv_one]

/-- The functions with value `1` at `0` are stable under finite products. -/
theorem evalZero_prod_eq_one {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ j ∈ s, evalZero (f j) = 1) : evalZero (∏ j ∈ s, f j) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact evalZero_mul_eq_one (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The functions with value `1` at `0` are the elements of `1 + q A₀`. -/
theorem evalZero_eq_one_iff_exists (x : RatFunc ℚ) :
    evalZero x = 1 ↔ ∃ y ∈ regularAtZero, x = 1 + RatFunc.X * y := by
  constructor
  · intro h
    exact (evalZero_eq_one_iff (mem_regularAtZero_of_evalZero_eq_one h)).mp h
  · rintro ⟨y, hy, rfl⟩
    exact evalZero_one_add_X_mul hy

/-- A positive power of a function regular at `0` with value `0` there has value `0` at `0`. -/
theorem evalZero_pow_eq_zero {w : RatFunc ℚ} (hw : w ∈ regularAtZero) (hw0 : evalZero w = 0)
    {n : ℕ} (hn : n ≠ 0) : evalZero (w ^ n) = 0 := by
  rw [evalZero_pow hw, hw0, zero_pow hn]

/-- The value at `0` of a positive power of `q` is `0`. -/
theorem evalZero_X_pow {n : ℕ} (hn : n ≠ 0) : evalZero ((RatFunc.X : RatFunc ℚ) ^ n) = 0 :=
  evalZero_pow_eq_zero X_mem_regularAtZero evalZero_X hn

/-!
## Finite families
-/

/-- A finite family of rational functions that are not all zero becomes, after multiplication by
a suitable power of `q`, a family of functions regular at `0` one of which has nonzero value at
`0`. -/
theorem exists_X_zpow_mul_mem_regularAtZero {ι : Type*} (s : Finset ι) (x : ι → RatFunc ℚ)
    (h : ∃ j ∈ s, x j ≠ 0) :
    ∃ k : ℤ, (∀ j ∈ s, RatFunc.X ^ k * x j ∈ regularAtZero) ∧
      ∃ j ∈ s, evalZero (RatFunc.X ^ k * x j) ≠ 0 := by
  classical
  obtain ⟨j₁, hj₁, hx₁⟩ := h
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (s.filter fun j => x j ≠ 0)
    (fun j => -ord (x j)) ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hx₁⟩⟩
  rw [Finset.mem_filter] at hj₀
  have hX : (RatFunc.X : RatFunc ℚ) ^ (-ord (x j₀)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  refine ⟨-ord (x j₀), ?_, j₀, hj₀.1, ?_⟩
  · intro j hj
    rcases eq_or_ne (x j) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_mem _
    · rw [mem_regularAtZero_iff_ord (mul_ne_zero hX h0), ord_X_zpow_mul' _ h0]
      have := hmax j (Finset.mem_filter.mpr ⟨hj, h0⟩)
      omega
  · refine IsRegularUnit.evalZero_ne_zero ?_
    rw [isRegularUnit_iff_ord (mul_ne_zero hX hj₀.2), ord_X_zpow_mul' _ hj₀.2, neg_add_cancel]

/-!
## Lattices
-/

section Lattice

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- `q L` is contained in `L`. -/
theorem X_smul_le (L : Submodule regularAtZero V) : (RatFunc.X : RatFunc ℚ) • L ≤ L := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact L.smul_mem ⟨RatFunc.X, X_mem_regularAtZero⟩ hy

/-- A vector lies in `q L` if and only if `q⁻¹` times it lies in `L`. -/
theorem mem_X_smul_iff (L : Submodule regularAtZero V) (x : V) :
    x ∈ (RatFunc.X : RatFunc ℚ) • L ↔ (RatFunc.X : RatFunc ℚ)⁻¹ • x ∈ L := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [inv_smul_smul₀ RatFunc.X_ne_zero]
  · intro h
    exact ⟨_, h, smul_inv_smul₀ RatFunc.X_ne_zero x⟩

/-- Modulo `q L`, multiplication of a vector of `L` by a function regular at `0` is
multiplication by its value at `0`. -/
theorem mk_smul_eq_evalZero_smul [Module ℚ V] (L : Submodule regularAtZero V)
    {a : RatFunc ℚ} (ha : a ∈ regularAtZero) {x : V} (hx : x ∈ L) :
    (Submodule.Quotient.mk (a • x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) =
      evalZero a • Submodule.Quotient.mk x := by
  obtain ⟨y, hy, hay⟩ := (evalZero_eq_iff ha (evalZero a)).mp rfl
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have h1 : a • x - evalZero a • x = (RatFunc.X : RatFunc ℚ) • (y • x) := by
    have h2 : a • x = (algebraMap ℚ (RatFunc ℚ) (evalZero a) + RatFunc.X * y) • x := by
      rw [← hay]
    rw [h2, add_smul, algebraMap_smul, add_sub_cancel_left, mul_smul]
  rw [h1]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (L.smul_mem ⟨y, hy⟩ hx)

/-- Vectors of an `A₀`-module `L` whose classes modulo `q L` are linearly independent over `ℚ`
are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_of_linearIndependent_mk [Module ℚ V] {ι : Type*}
    (L : Submodule regularAtZero V) (b : ι → V) (hb : ∀ j, b j ∈ L)
    (h : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (b j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L))) :
    LinearIndependent (RatFunc ℚ) b := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, j₀, hj₀, hne⟩ := exists_X_zpow_mul_mem_regularAtZero s g hcon
  have h1 : ∑ j ∈ s, (RatFunc.X ^ k * g j) • b j = 0 := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hg, smul_zero]
  have h2 := congrArg ((RatFunc.X : RatFunc ℚ) • L).mkQ h1
  rw [map_sum, map_zero] at h2
  simp only [Submodule.mkQ_apply] at h2
  rw [Finset.sum_congr rfl fun j hj => mk_smul_eq_evalZero_smul L (hk j hj) (hb j)] at h2
  exact hne (h s _ h2 j₀ hj₀)

/-!
### Orthogonal families with norms in `1 + q A₀`
-/

/-- The value of a bilinear form on a combination of pairwise orthogonal vectors. -/
theorem bilin_sum_smul_self {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {ι : Type*} (s : Finset ι) (β : LinearMap.BilinForm K W) (t : ι → W) (a : ι → K)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → β (t j) (t k) = 0) :
    β (∑ j ∈ s, a j • t j) (∑ j ∈ s, a j • t j) = ∑ j ∈ s, β (t j) (t j) * a j ^ 2 := by
  classical
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single j]
  · ring
  · intro k hk hkj
    rw [horth k hk j hj hkj, mul_zero]
  · intro h
    exact absurd hj h

/-- A combination `x` of pairwise orthogonal vectors with norms in `1 + q A₀`, such that
`(x, x)` lies in `1 + q A₀` and the square of the coefficient of the vector of index `j₀` has
value `1` at `0`: the other coefficients lie in `q A₀`. -/
theorem exists_eq_X_mul_of_bilin_self {ι : Type*} (s : Finset ι)
    (β : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V) (a : ι → RatFunc ℚ)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → β (t j) (t k) = 0)
    (hnorm : ∀ j ∈ s, evalZero (β (t j) (t j)) = 1)
    (h : evalZero (β (∑ j ∈ s, a j • t j) (∑ j ∈ s, a j • t j)) = 1) {j₀ : ι} (hj₀ : j₀ ∈ s)
    (h₀ : evalZero (a j₀) ^ 2 = 1) :
    ∀ j ∈ s, j ≠ j₀ → ∃ y ∈ regularAtZero, a j = RatFunc.X * y := by
  rw [bilin_sum_smul_self s β t a horth] at h
  exact exists_eq_X_mul_of_sum_mul_sq s _ a
    (fun j hj => (evalZero_eq_one_iff_exists _).mp (hnorm j hj))
    ((evalZero_eq_one_iff_exists _).mp h) hj₀ h₀

/-- A combination `x` of pairwise orthogonal vectors `t j` with norms in `1 + q A₀`, such that
`(x, x)` and the coefficient of `t j₀` lie in `1 + q A₀`, is congruent to `t j₀` modulo `q`
times the `A₀`-span of the `t j`. -/
theorem sub_mem_X_smul_span_of_bilin_self {ι : Type*} (s : Finset ι)
    (β : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V) (a : ι → RatFunc ℚ)
    (horth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → β (t j) (t k) = 0)
    (hnorm : ∀ j ∈ s, evalZero (β (t j) (t j)) = 1)
    (h : evalZero (β (∑ j ∈ s, a j • t j) (∑ j ∈ s, a j • t j)) = 1) {j₀ : ι} (hj₀ : j₀ ∈ s)
    (h₀ : evalZero (a j₀) = 1) :
    ∑ j ∈ s, a j • t j - t j₀ ∈
      (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (t '' (s : Set ι)) := by
  classical
  have hrest := exists_eq_X_mul_of_bilin_self s β t a horth hnorm h hj₀
    (by rw [h₀, one_pow])
  have hmem : ∀ j ∈ s, t j ∈ Submodule.span regularAtZero (t '' (s : Set ι)) := fun j hj =>
    Submodule.subset_span ⟨j, hj, rfl⟩
  have key : ∀ (y : RatFunc ℚ), y ∈ regularAtZero → ∀ j ∈ s, (RatFunc.X * y) • t j ∈
      (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (t '' (s : Set ι)) := by
    intro y hy j hj
    rw [mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      ((Submodule.span regularAtZero (t '' (s : Set ι))).smul_mem ⟨y, hy⟩ (hmem j hj))
  rw [← Finset.add_sum_erase s _ hj₀, add_sub_right_comm]
  refine add_mem ?_ (sum_mem fun j hj => ?_)
  · obtain ⟨y, hy, hay⟩ := (evalZero_eq_one_iff_exists _).mp h₀
    have h1 : a j₀ • t j₀ - t j₀ = (RatFunc.X * y) • t j₀ := by
      rw [hay, add_smul, one_smul, add_sub_cancel_left]
    rw [h1]
    exact key y hy j₀ hj₀
  · obtain ⟨y, hy, hay⟩ := hrest j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [hay]
    exact key y hy j (Finset.mem_of_mem_erase hj)

end Lattice

/-!
## Quantum integers and Gaussian binomial coefficients at a parameter in `q A₀`
-/

section QNumber

open QuantumGroup

variable {v : (RatFunc ℚ)ˣ}

/-- For `v` in `q A₀`, for instance `v = q ^ d` with `d ≥ 1`, the product `v ^ n [n + 1]_v`
is `1 + v ^ 2 + ⋯ + v ^ (2 n)`, which lies in `1 + q A₀`. -/
theorem evalZero_pow_mul_qInt (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (n : ℕ) :
    evalZero ((v : RatFunc ℚ) ^ n * qInt v ((n : ℤ) + 1)) = 1 := by
  induction n with
  | zero => simp [qInt_one]
  | succ m ih =>
    have hne : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
    have h1 : (v : RatFunc ℚ) ^ (m + 1) * qInt v (((m + 1 : ℕ) : ℤ) + 1) =
        (v : RatFunc ℚ) ^ m * qInt v ((m : ℤ) + 1) + (v : RatFunc ℚ) ^ (2 * m + 2) := by
      have h2 := qInt_natCast_succ' v (m + 1)
      rw [h2, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_natCast]
      push_cast
      field_simp
      ring
    rw [h1, evalZero_add (mem_regularAtZero_of_evalZero_eq_one ih) (pow_mem hv _), ih,
      evalZero_pow_eq_zero hv hv0 (by omega), add_zero]

/-- For `v` in `q A₀`, for instance `v = q ^ d` with `d ≥ 1`, and `k ≤ n`, the product
`v ^ (k (n - k)) [n choose k]_v` lies in `1 + q A₀`. -/
theorem evalZero_pow_mul_qBinomial (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {n k : ℕ} (hk : k ≤ n) :
    evalZero ((v : RatFunc ℚ) ^ (k * (n - k)) * qBinomial v n k) = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        have hne : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
        have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
        have e2 : k + 1 + m - (k + 1) = m := by omega
        have e3 : k + 1 + m - k = m + 1 := by omega
        have h1 : (v : RatFunc ℚ) ^ ((k + 1) * (k + 1 + m + 1 - (k + 1))) *
            qBinomial v (k + 1 + m + 1) (k + 1) =
            (v : RatFunc ℚ) ^ ((k + 1) * (k + 1 + m - (k + 1))) * qBinomial v (k + 1 + m) (k + 1) +
              (v : RatFunc ℚ) ^ (2 * (m + 1)) *
                ((v : RatFunc ℚ) ^ (k * (k + 1 + m - k)) * qBinomial v (k + 1 + m) k) := by
          rw [e1, e2, e3, qBinomial_succ_succ, Units.val_zpow_eq_zpow_val,
            Units.val_zpow_eq_zpow_val, zpow_neg,
            show ((k + 1 + m : ℕ) : ℤ) - (k : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
            show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
          field_simp
          ring
        have ih1 := ih (k := k + 1) (by omega)
        have ih2 := ih (k := k) (by omega)
        rw [h1, evalZero_add (mem_regularAtZero_of_evalZero_eq_one ih1)
          (mul_mem (pow_mem hv _) (mem_regularAtZero_of_evalZero_eq_one ih2)), ih1,
          evalZero_mul (pow_mem hv _) (mem_regularAtZero_of_evalZero_eq_one ih2),
          evalZero_pow_eq_zero hv hv0 (by omega), zero_mul, add_zero]

/-- The parameter `q ^ d` with `d ≥ 1` is regular at `0` with value `0` there. -/
theorem evalZero_mk0_X_pow {d : ℕ} (hd : d ≠ 0) :
    ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
        regularAtZero ∧
      evalZero ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) = 0 := by
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  exact ⟨pow_mem X_mem_regularAtZero d, evalZero_X_pow hd⟩

end QNumber

end Crystal
