/-
Commuting matrices of SL₂ with the traces of diagonal matrices are simultaneously triangular.
-/
import Canon.Lemmas.APolynomial.Examples

/-!
# Commuting matrices of `SL₂` with prescribed traces

Two commuting matrices `A` and `B` of `SL₂` over a field have a common eigenvector when their
traces are of the form `a + a⁻¹` and `b + b⁻¹`; if moreover the trace of `A * B` is
`a * b + (a * b)⁻¹`, the eigenvalues on a common eigenvector can be taken to be `a` and `b`, or
`a⁻¹` and `b⁻¹`.  This identifies the pairs of eigenvalues of the representations of a group on
two commuting elements with the characters of the restrictions to the subgroup they generate.

* `SL2Triangular.exists_conj_of_commute_of_apply_one_zero`: the case of an upper triangular `A`.
* `SL2Triangular.exists_conj_of_commute_of_trace`: the general case.
-/

open Matrix

namespace SL2Triangular

variable {K : Type*} [Field K]

/-- Let `A` be an upper triangular matrix of `SL₂` with upper left entry `a`, and `B` a matrix
commuting with `A` such that the traces of `B` and of `A * B` are those of the diagonal matrices
with upper left entries `b` and `a * b`. Then one matrix conjugates `A` and `B` to upper
triangular matrices with upper left entries `a` and `b`, or `a⁻¹` and `b⁻¹`. -/
theorem exists_conj_of_commute_of_apply_one_zero (A B : SpecialLinearGroup (Fin 2) K)
    (hc : B * A = A * B) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hA10 : A 1 0 = 0) (hA00 : A 0 0 = a)
    (hB : B 0 0 + B 1 1 = b + b⁻¹) (hP : (A * B) 0 0 + (A * B) 1 1 = a * b + (a * b)⁻¹) :
    ∃ Q : SpecialLinearGroup (Fin 2) K, (Q⁻¹ * A * Q) 1 0 = 0 ∧ (Q⁻¹ * B * Q) 1 0 = 0 ∧
      ((Q⁻¹ * A * Q) 0 0 = a ∧ (Q⁻¹ * B * Q) 0 0 = b ∨
        (Q⁻¹ * A * Q) 0 0 = a⁻¹ ∧ (Q⁻¹ * B * Q) 0 0 = b⁻¹) := by
  by_cases hs : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0
  · have hB10 : B 1 0 = 0 := apply_one_zero_eq_zero_of_commute hA10 hc hs
    have hm := apply_zero_zero_mul_apply_one_one hB10
    have ha' := apply_zero_zero_mul_apply_one_one hA10
    rw [hA00] at ha'
    have E1 : b * (B 0 0 + B 1 1) = b ^ 2 + 1 := by
      rw [hB]
      field_simp
    have key : (B 0 0 - b) * (B 0 0 * b - 1) = 0 := by
      linear_combination B 0 0 * E1 - b * hm
    have hone : ∀ X : SpecialLinearGroup (Fin 2) K,
        (1 : SpecialLinearGroup (Fin 2) K)⁻¹ * X * 1 = X :=
      fun X => by group
    rcases mul_eq_zero.1 key with h | h
    · refine ⟨1, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · rw [hone]; exact hA10
      · rw [hone]; exact hB10
      · rw [hone]; exact hA00
      · rw [hone]; exact sub_eq_zero.1 h
    · have hmb : B 0 0 * b = 1 := sub_eq_zero.1 h
      have hn : B 1 1 = b := by
        have h1 : B 0 0 * (B 1 1 - b) = 0 := by
          linear_combination hm - hmb
        exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (apply_zero_zero_ne_zero hB10))
      have E2 : a * b * (a * B 0 0 + A 1 1 * b) = (a * b) ^ 2 + 1 := by
        have h1 : (A * B) 0 0 + (A * B) 1 1 = a * B 0 0 + A 1 1 * b := by
          rw [coe_mul_apply, coe_mul_apply, hB10, hA10, hA00, hn]
          ring
        rw [← h1, hP]
        have hab : a * b ≠ 0 := mul_ne_zero ha hb
        field_simp
      have key2 : (a ^ 2 - 1) * (b ^ 2 - 1) = 0 := by
        linear_combination (-1 : K) * E2 + a ^ 2 * hmb + b ^ 2 * ha'
      rcases mul_eq_zero.1 key2 with h2 | h2
      · refine ⟨1, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [hone]; exact hA10
        · rw [hone]; exact hB10
        · rw [hone, hA00]
          refine eq_inv_of_mul_eq_one_left ?_
          linear_combination h2
        · rw [hone]; exact eq_inv_of_mul_eq_one_left hmb
      · refine ⟨1, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
        · rw [hone]; exact hA10
        · rw [hone]; exact hB10
        · rw [hone]; exact hA00
        · rw [hone]
          have h3 : b * (B 0 0 - b) = 0 := by
            linear_combination hmb - h2
          exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hb)
  · simp only [not_or, not_not] at hs
    obtain ⟨Q, hQ1, hQ2⟩ := exists_conj_of_trace B hb hB
    have hcomm : A * Q = Q * A := by
      apply Subtype.ext
      ext i j
      show (A * Q) i j = (Q * A) i j
      rw [coe_mul_apply, coe_mul_apply]
      fin_cases i <;> fin_cases j <;> simp [hs.2, hA10, ← hs.1] <;> ring
    have hA' : Q⁻¹ * A * Q = A := by
      rw [mul_assoc, hcomm]
      group
    refine ⟨Q, ?_, hQ1, Or.inl ⟨?_, hQ2⟩⟩
    · rw [hA']
      exact hA10
    · rw [hA']
      exact hA00

/-- Commuting matrices `A` and `B` of `SL₂` whose traces, and the trace of whose product, are
those of the diagonal matrices with upper left entries `a`, `b` and `a * b`, are conjugate by one
matrix to upper triangular matrices with upper left entries `a` and `b`, or `a⁻¹` and `b⁻¹`. -/
theorem exists_conj_of_commute_of_trace (A B : SpecialLinearGroup (Fin 2) K) (hAB : A * B = B * A)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hA : A 0 0 + A 1 1 = a + a⁻¹)
    (hB : B 0 0 + B 1 1 = b + b⁻¹) (hP : (A * B) 0 0 + (A * B) 1 1 = a * b + (a * b)⁻¹) :
    ∃ P : SpecialLinearGroup (Fin 2) K, (P⁻¹ * A * P) 1 0 = 0 ∧ (P⁻¹ * B * P) 1 0 = 0 ∧
      ((P⁻¹ * A * P) 0 0 = a ∧ (P⁻¹ * B * P) 0 0 = b ∨
        (P⁻¹ * A * P) 0 0 = a⁻¹ ∧ (P⁻¹ * B * P) 0 0 = b⁻¹) := by
  obtain ⟨P, hP1, hP2⟩ := exists_conj_of_trace A ha hA
  have hc : P⁻¹ * B * P * (P⁻¹ * A * P) = P⁻¹ * A * P * (P⁻¹ * B * P) := by
    rw [show P⁻¹ * B * P * (P⁻¹ * A * P) = P⁻¹ * (B * A) * P by group, ← hAB]
    group
  have hB' : (P⁻¹ * B * P) 0 0 + (P⁻¹ * B * P) 1 1 = b + b⁻¹ := by
    have h := conj_trace P⁻¹ B
    rw [inv_inv] at h
    rw [h, hB]
  have hP' : (P⁻¹ * A * P * (P⁻¹ * B * P)) 0 0 + (P⁻¹ * A * P * (P⁻¹ * B * P)) 1 1 =
      a * b + (a * b)⁻¹ := by
    have h := conj_trace P⁻¹ (A * B)
    rw [inv_inv] at h
    rw [show P⁻¹ * A * P * (P⁻¹ * B * P) = P⁻¹ * (A * B) * P by group, h, hP]
  obtain ⟨Q, h⟩ := exists_conj_of_commute_of_apply_one_zero _ _ hc ha hb hP1 hP2 hB' hP'
  refine ⟨P * Q, ?_⟩
  rwa [show (P * Q)⁻¹ * A * (P * Q) = Q⁻¹ * (P⁻¹ * A * P) * Q by group,
    show (P * Q)⁻¹ * B * (P * Q) = Q⁻¹ * (P⁻¹ * B * P) * Q by group]

end SL2Triangular
