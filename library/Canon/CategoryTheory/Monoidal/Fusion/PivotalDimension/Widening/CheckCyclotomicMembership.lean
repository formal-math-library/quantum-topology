import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension

namespace CategoryTheory.PivotalDimensionCyclotomicChecks

open IntermediateField Polynomial

/-- A finite set of elements each of which is a root of unity of nonzero order has a common
nonzero exponent. -/
theorem exists_common_exponent {F : Type*} [CommMonoid F] (T : Finset F)
    (hT : ∀ t ∈ T, ∃ n : ℕ, n ≠ 0 ∧ t ^ n = 1) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ t ∈ T, t ^ N = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T haT ih =>
    obtain ⟨N, hN, hNT⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨m, hm, ha⟩ := hT a (Finset.mem_insert_self a T)
    refine ⟨N * m, mul_ne_zero hN hm, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [mul_comm, pow_mul, ha, one_pow]
    · rw [pow_mul, hNT t ht, one_pow]

end CategoryTheory.PivotalDimensionCyclotomicChecks
