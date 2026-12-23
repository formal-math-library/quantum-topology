import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Rational
import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass

/-!
# Division of the divisor classes of a complex curve field

The classes of degree zero are those of the Riemann surface of places, so they are divisible.

## Main results

* `exists_nsmul_eq`.
-/

open AlgebraicSet Module

noncomputable section

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

omit [IsCurveField ℂ K] in
/-- The degree of a multiple. -/
theorem degree_nsmul (n : ℕ) (D : Place ℂ K →₀ ℤ) : degree (n • D) = n * degree D := by
  induction n with
  | zero => simp [degree]
  | succ i ih =>
    rw [succ_nsmul, show degree (i • D + D) = degree (i • D) + degree D from
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
    push_cast
    ring

/-- A divisor is that of an element exactly when it is that of a meromorphic function. -/
theorem mem_principalDivisors_iff (D : Place ℂ K →₀ ℤ) :
    D ∈ principalDivisors (Surface K) ↔ D ∈ CurveField.principalDivisors ℂ K :=
  isWeakSolution_iff_exists_principal D

/-- **Classes are divisible in degrees that are multiples.** -/
theorem exists_nsmul_eq {n : ℕ} (hn : n ≠ 0) {D : Place ℂ K →₀ ℤ} {d : ℤ}
    (hD : degree D = n * d) : ∃ c : DivisorClass ℂ K, n • c = D := by
  obtain ⟨x⟩ : Nonempty (Surface K) := inferInstance
  set S : Place ℂ K →₀ ℤ := Finsupp.single x.place d
  have hS : degree S = d := Finsupp.sum_single_index rfl
  have h0 : degree (D - n • S) = 0 := by
    rw [degree_sub, degree_nsmul, hS, hD, sub_self]
  obtain ⟨E, hE⟩ : ∃ E : Place ℂ K →₀ ℤ, D - n • S - n • E ∈ principalDivisors (Surface K) :=
    (exists_nsmul_add_mem_principalDivisors (X := Surface K) (D := D - n • S) h0 hn).imp
      fun _ h => h.2
  refine ⟨((E + S : Place ℂ K →₀ ℤ) : DivisorClass ℂ K), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
  rw [nsmul_add, sub_add_eq_sub_sub_swap]
  exact (mem_principalDivisors_iff _).1 hE

end CurveField.Complex
