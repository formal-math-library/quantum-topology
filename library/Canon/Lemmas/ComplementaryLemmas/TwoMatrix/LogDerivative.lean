import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Logarithmic derivatives

* `derivation_det_eq_trace`: Jacobi's formula `D (det M) = Tr (adj M D M)` for a derivation `D`.
* `IsLogDeriv`: `D a = a r` after a change of rings; this is used where `a` is a determinant whose
  matrix is invertible only after the change of rings.
-/

open Finset Matrix

namespace ComplementaryLemmas.TwoMatrix

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The derivative of a product. -/
theorem derivation_prod [DecidableEq ι] (D : Derivation k A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, D (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      mul_sum, add_comm, mul_comm (∏ i ∈ s, f i)]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      prod_insert fun h => ha (mem_of_mem_erase h), mul_left_comm]

/-- **Jacobi's formula** for the derivative of a determinant. -/
theorem derivation_det_eq_trace [Fintype ι] [DecidableEq ι] (D : Derivation k A A)
    (M : Matrix ι ι A) : D M.det = (M.adjugate * M.map D).trace := by
  have h (j : ι) : (M.adjugate * M.map D) j j = (M.updateCol j fun i => D (M i j)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [Matrix.trace]
  simp only [diag_apply, h, det_apply]
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, smul_sum]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [← mul_prod_erase _ _ (mem_univ j), updateCol_self]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [updateCol_ne (ne_of_mem_erase hi)]

/-- The derivative of a product of matrices. -/
theorem map_derivation_mul [Fintype ι] (D : Derivation k A A) (M N : Matrix ι ι A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, mul_apply, map_sum, D.leibniz, sum_add_distrib,
    smul_eq_mul]
  rw [add_comm]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_comm _ _)

/-- The derivative of a power of a matrix. -/
theorem map_derivation_pow [Fintype ι] [DecidableEq ι] (D : Derivation k A A) (M : Matrix ι ι A)
    (n : ℕ) : (M ^ n).map D = ∑ i ∈ range n, M ^ i * M.map D * M ^ (n - 1 - i) := by
  induction n with
  | zero =>
    ext i j
    rw [range_zero, sum_empty, pow_zero, Matrix.map_apply, one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, map_derivation_mul, ih, sum_range_succ, Finset.sum_mul]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have h := mem_range.1 hi
      rw [Matrix.mul_assoc _ _ M, ← pow_succ, show n - 1 - i + 1 = n + 1 - 1 - i by omega]
    · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]

/-- The derivative of the trace of a power of a matrix. -/
theorem derivation_trace_pow [Fintype ι] [DecidableEq ι] (D : Derivation k A A) (M : Matrix ι ι A)
    (n : ℕ) : D (M ^ n).trace = n • (M ^ (n - 1) * M.map D).trace := by
  rw [AddMonoidHom.map_trace, map_derivation_pow, trace_sum, ← card_range n, ← sum_const,
    card_range]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.1 hi
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, show n - 1 - i + i = n - 1 by omega]

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The element `r` is the logarithmic derivative of `a` after the change of rings `π`. -/
def IsLogDeriv (D : Derivation k A A) (π : A →ₐ[k] B) (a : A) (r : B) : Prop := π (D a) = π a * r

namespace IsLogDeriv

variable {D : Derivation k A A} {π : A →ₐ[k] B}

/-- The logarithmic derivative of one. -/
theorem one : IsLogDeriv D π 1 0 := by simp [IsLogDeriv]

/-- The logarithmic derivative of a product. -/
theorem mul {a b : A} {r s : B} (ha : IsLogDeriv D π a r) (hb : IsLogDeriv D π b s) :
    IsLogDeriv D π (a * b) (r + s) := by
  rw [IsLogDeriv] at *
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, ha, hb]
  ring

/-- The logarithmic derivative of a finite product. -/
theorem prod (s : Finset ι) {a : ι → A} {r : ι → B} (h : ∀ i ∈ s, IsLogDeriv D π (a i) (r i)) :
    IsLogDeriv D π (∏ i ∈ s, a i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The logarithmic derivative of a determinant. -/
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι A} {W : Matrix ι ι B}
    (hW : M.map π * W = 1) : IsLogDeriv D π M.det (W * (M.map D).map π).trace := by
  have h : M.adjugate.map π = (M.map π).det • W := by
    have h1 := congrArg (fun N => N * W) (adjugate_mul (M.map π))
    rw [Matrix.mul_assoc, hW, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h1
    rw [← h1]
    exact π.map_adjugate M
  rw [IsLogDeriv, derivation_det_eq_trace, AddMonoidHom.map_trace, Matrix.map_mul, h,
    Matrix.smul_mul, trace_smul, smul_eq_mul, AlgHom.map_det]
  rfl

end IsLogDeriv

end ComplementaryLemmas.TwoMatrix
