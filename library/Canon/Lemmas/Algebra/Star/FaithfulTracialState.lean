/-
Faithful tracial states by positivity.
-/
import Canon.Algebra.Star.TracialState

/-!
# Faithful tracial states

A positive functional takes conjugate values at adjoint elements.  So a trace with the value one at
the unit is a faithful tracial state when it is positive and vanishes at `a* a` for `a = 0` alone.

## Main results

* `LinearMap.isFaithfulTracialState_iff_nonneg`
-/

open scoped ComplexConjugate ComplexOrder

namespace LinearMap

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {τ : A →ₗ[ℂ] ℂ}

/-- **A faithful tracial state is a positive functional** with the value one at the unit that is a
trace and vanishes at `a* a` only for `a = 0`. -/
theorem isFaithfulTracialState_iff_nonneg : IsFaithfulTracialState τ ↔
    τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧ (∀ a, 0 ≤ τ (star a * a)) ∧
      ∀ a, τ (star a * a) = 0 → a = 0 := by
  constructor
  · rintro ⟨h1, ht, -, hp⟩
    refine ⟨h1, ht, fun a => ?_, fun a h => by_contra fun ha => (hp a ha).ne' h⟩
    by_cases ha : a = 0
    · simp [ha]
    · exact (hp a ha).le
  · rintro ⟨h1, ht, hp, hf⟩
    refine ⟨h1, ht, fun a => ?_, fun a ha => (hp a).lt_of_ne fun h => ha (hf a h.symm)⟩
    -- the numbers at `1 + a` and `1 + i a` are real
    have h2 := fun a => (Complex.nonneg_iff.1 (hp a)).2
    have h3 := h2 (1 + a)
    have h4 := h2 (1 + Complex.I • a)
    have h5 := h2 a
    simp only [star_add, star_one, star_smul, mul_add, add_mul, one_mul, mul_one, map_add, h1,
      smul_mul_assoc, map_smul, smul_eq_mul] at h3 h4
    apply Complex.ext <;> simp at h3 h4 ⊢ <;> linarith

end LinearMap
