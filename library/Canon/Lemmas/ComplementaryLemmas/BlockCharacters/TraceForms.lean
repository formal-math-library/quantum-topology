import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Pi

/-!
# Trace forms on products of matrix algebras

* `ComplementaryLemmas.exists_eq_sum_mul_trace`: a linear form on a finite product of matrix algebras over
  a field that does not see the order of a product is a combination of the traces of the factors.
-/

namespace ComplementaryLemmas

open Matrix

/-- A linear form `φ` on `n × n` matrices with `φ(xy) = φ(yx)` is a multiple of the trace. -/
theorem exists_eq_mul_trace {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (φ : Matrix n n K →ₗ[K] K) (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    ∃ c : K, ∀ x, φ x = c * x.trace := by
  rcases isEmpty_or_nonempty n with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun x => by rw [Subsingleton.elim x 0, map_zero, zero_mul]⟩
  refine ⟨φ (single i₀ i₀ 1), fun x => ?_⟩
  have hdiag : ∀ i, φ (single i i 1) = φ (single i₀ i₀ 1) := fun i => by
    have h := hφ (single i i₀ 1) (single i₀ i 1)
    rwa [single_mul_single_same, single_mul_single_same, one_mul] at h
  have hoff : ∀ i j, i ≠ j → φ (single i j 1) = 0 := fun i j hij => by
    have h := hφ (single i i 1) (single i j 1)
    rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, one_mul, map_zero] at h
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  have h : ∀ i j, φ (single i j (x i j)) = if i = j then φ (single i₀ i₀ 1) * x i i else 0 := by
    intro i j
    have h1 : single i j (x i j) = x i j • single i j (1 : K) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [hdiag, mul_comm]
    · rw [hoff i j hij, mul_zero]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace, diag_apply,
    Finset.mul_sum]

/-- A linear form `φ` on a finite product of matrix algebras with `φ(xy) = φ(yx)` is a combination
of the traces of the factors. -/
theorem exists_eq_sum_mul_trace {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (φ : (∀ i, Matrix (n i) (n i) K) →ₗ[K] K) (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    ∃ c : ι → K, ∀ x, φ x = ∑ i, c i * (x i).trace := by
  have h : ∀ i, ∃ c : K, ∀ x, φ (Pi.single i x) = c * x.trace := fun i =>
    exists_eq_mul_trace (φ ∘ₗ LinearMap.single K (fun i => Matrix (n i) (n i) K) i) fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.coe_single, Pi.single_mul, hφ]
  choose c hc using h
  refine ⟨c, fun x => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, hc]

end ComplementaryLemmas
