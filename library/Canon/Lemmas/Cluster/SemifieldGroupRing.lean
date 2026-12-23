import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.DivisibleHull

/-!
# The group ring of a semifield is a domain

The multiplicative group of a coefficient semifield is torsion-free, since an element `p` with
`p ^ m = 1` fixes the non-zero sum `1 ⊕ p ⊕ ⋯ ⊕ p ^ (m - 1)`; so its group ring over `ℤ` is a
domain.
-/

namespace ClusterAlgebra.CoefficientSemifield

variable (P : Type*) [CoefficientSemifield P]

/-- Right distributivity of the group product over the auxiliary addition. -/
theorem mul_add' (a b c : P) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, CoefficientSemifield.add_mul, mul_comm b, mul_comm c]

/-- For every `m` there is an element `s` with `p * s + 1 = s + p ^ (m + 1)`, namely the sum
`1 ⊕ p ⊕ ⋯ ⊕ p ^ m`. -/
theorem exists_mul_add_one (p : P) (m : ℕ) : ∃ s : P, p * s + 1 = s + p ^ (m + 1) := by
  induction m with
  | zero => exact ⟨1, by rw [pow_one, mul_one, add_comm]⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + p ^ (m + 1), ?_⟩
    rw [mul_add' P, ← pow_succ' p (m + 1), add_right_comm, hs]

/-- An element of a semifield with `p ^ (m + 1) = 1` is `1`. -/
theorem eq_one_of_pow_eq_one (p : P) (m : ℕ) (h : p ^ (m + 1) = 1) : p = 1 := by
  cases m with
  | zero => simpa using h
  | succ m =>
    obtain ⟨s, hs⟩ := exists_mul_add_one P p m
    -- `p * (s + p ^ (m + 1)) = p * s + 1 = s + p ^ (m + 1)`
    have h1 : p * (s + p ^ (m + 1)) = s + p ^ (m + 1) := by
      rw [mul_add' P, ← pow_succ' p (m + 1), h, hs]
    exact mul_eq_right.1 h1

/-- The multiplicative group of a semifield is torsion-free. -/
theorem isMulTorsionFree : IsMulTorsionFree P := by
  refine ⟨fun n hn a b hab => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine div_eq_one.1 (eq_one_of_pow_eq_one P (a / b) m ?_)
  rw [div_pow]
  exact div_eq_one.2 hab

/-- The group ring `ℤP` of a semifield is a domain. -/
theorem isDomain_groupRing : IsDomain (MonoidAlgebra ℤ P) := by
  have := isMulTorsionFree P
  have : IsAddTorsionFree (Additive P) := inferInstance
  have : TwoUniqueSums (Additive P) :=
    TwoUniqueSums.of_injective_addHom (DivisibleHull.coeAddMonoidHom (Additive P)).toAddHom
      DivisibleHull.coe_injective inferInstance
  have : TwoUniqueProds P :=
    TwoUniqueProds.of_injective_mulHom
      (⟨fun p => Multiplicative.ofAdd (Additive.ofMul p), fun _ _ => rfl⟩ : P →ₙ* _)
      (fun _ _ h => h) (inferInstance : TwoUniqueProds (Multiplicative (Additive P)))
  exact inferInstance

end ClusterAlgebra.CoefficientSemifield
