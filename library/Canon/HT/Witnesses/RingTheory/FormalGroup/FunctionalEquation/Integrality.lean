import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.FunctionalEquation.Integrality

/-- The functional-equation data of `f_{θ_n}(X) = X + p⁻¹ f_{θ_n}(X^{p^n})`: `ℤ ⊂ ℚ`, `σ = id`,
`q = p`, `𝔞 = pℤ`, `sₙ = p⁻¹`, `sᵢ = 0` for `i ≠ n`. The Frobenius condition (2.1.2) is Fermat's
little theorem `a ^ p ≡ a mod p`.
See more: Hazewinkel, Formal Groups and Applications, §2.1 (Example 2.1.5) and §3.2. -/
def thetaData (p : ℕ) (hp : p.Prime) (n : ℕ+) : FunctionalEquationData ℤ ℚ where
  injective := Int.cast_injective
  σ := RingHom.id ℚ
  p := p
  p_prime := hp
  q := p
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  𝔞 := Ideal.span {(p : ℤ)}
  s := fun i ↦ if i = n then (p : ℚ)⁻¹ else 0
  frobenius := fun a ↦ ⟨a - a ^ p,
    Ideal.mem_span_singleton.2 (Int.ModEq.pow_prime_eq_self hp a).dvd, by
      simp only [algebraMap_int_eq, eq_intCast, RingHom.id_apply, Int.cast_add, Int.cast_sub,
        Int.cast_pow]
      ring⟩
  p_mem := Ideal.subset_span (by simp)
  s_mul_mem := fun i a ha ↦ by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    split_ifs
    · refine RingHom.mem_range.2 ⟨k, ?_⟩
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_natCast]
      field_simp
    · exact RingHom.mem_range.2 ⟨0, by simp⟩
  σ_mul_mem := fun _ _ h ↦ h

/-- The data of `f_{θ_2}` at the prime `3`: `ℤ ⊂ ℚ`, `σ = id`, `q = 3`, `𝔞 = 3ℤ`, `s₂ = 1/3`,
`sᵢ = 0` for `i ≠ 2`.
See more: Hazewinkel, Formal Groups and Applications, §2.1 (Example 2.1.5) and §3.2. -/
def thetaDataThreeTwo : FunctionalEquationData ℤ ℚ := thetaData 3 Nat.prime_three 2

/-- The instance is not degenerate: `q = 3`, `𝔞 = 3ℤ ≠ ℤ`, `s₂ = 1/3 ∉ ℤ`, `s₁ = 0`. -/
theorem thetaDataThreeTwo_spec : thetaDataThreeTwo.q = 3 ∧
    thetaDataThreeTwo.𝔞 = Ideal.span {3} ∧ thetaDataThreeTwo.𝔞 ≠ ⊤ ∧
    thetaDataThreeTwo.s 2 = 1 / 3 ∧ thetaDataThreeTwo.s 1 = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · change Ideal.span {((3 : ℕ) : ℤ)} ≠ ⊤
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega
  · simp [thetaDataThreeTwo, thetaData]
  · simp [thetaDataThreeTwo, thetaData]

end HT.Witnesses.RingTheory.FormalGroup.FunctionalEquation.Integrality

