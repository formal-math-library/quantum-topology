import Canon.DAHA.TypeA.WeightLaurent
import Canon.Lemmas.DAHA.TypeA.WeightLattice
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the Laurent polynomials on the weight lattice

`X_1 ⋯ X_N = 1`, monomials multiply as weights add, two monomials agree exactly when their exponents
differ by a multiple of `(1, …, 1)`, and the ring is the group algebra of a lattice of rank `n`.
-/

namespace DAHA.TypeA.WeightLaurentSanity

variable {K : Type*} [Field K] {n : ℕ}

/-- In the quotient `X_1 ⋯ X_N = 1`. -/
theorem weightLaurent_product :
    (Submodule.Quotient.mk (mon fun _ => 1) : WeightLaurent K n) = Submodule.Quotient.mk 1 :=
  (Submodule.Quotient.eq _).2 ⟨1, by simp⟩

/-- Two monomials agree exactly when their exponents have the same weight. -/
theorem weightLaurent_mon_eq_iff (a b : Exponent n) :
    (Submodule.Quotient.mk (mon a) : WeightLaurent K n) = Submodule.Quotient.mk (mon b) ↔
      ∃ m : ℤ, b = a + fun _ => m := by
  rw [← weightLaurentEquiv.injective.eq_iff, weightLaurentEquiv_mon, weightLaurentEquiv_mon,
    ← weightCoords_eq_iff]
  exact ⟨fun h => AddMonoidAlgebra.single_left_injective one_ne_zero h, fun h => by rw [h]⟩

/-- In the quotient of two variables `X_1 ≠ 1`. -/
theorem weightLaurent_ne :
    (Submodule.Quotient.mk (mon ![1, 0]) : WeightLaurent ℚ 1) ≠ Submodule.Quotient.mk 1 := by
  intro h
  rw [← mon_zero, weightLaurent_mon_eq_iff] at h
  obtain ⟨m, hm⟩ := h
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  simp at h0 h1
  omega

/-- The classes multiply as the weights add, `X_a X_b = X_(a + b)`, and in two variables
`X_(ω_1)` is invertible with inverse the class of `X_2`. -/
theorem weightLaurent_mul :
    (∀ a b : Exponent n, Ideal.Quotient.mk (weightIdeal K n) (mon a) *
        Ideal.Quotient.mk (weightIdeal K n) (mon b) =
          (Ideal.Quotient.mk (weightIdeal K n) (mon (a + b)) : WeightLaurent K n)) ∧
      Ideal.Quotient.mk (weightIdeal K 1) (mon ![1, 0]) *
        Ideal.Quotient.mk (weightIdeal K 1) (mon ![0, 1]) = (1 : WeightLaurent K 1) := by
  refine ⟨fun a b => by rw [← map_mul, mon_mul], ?_⟩
  rw [← map_mul, mon_mul, show (![1, 0] + ![0, 1] : Exponent 1) = fun _ => 1 from
    funext fun j => by fin_cases j <;> rfl]
  exact weightLaurent_product

/-- The ring is the group algebra of `P ≅ ℤ^n`: the class of `X^a` is the weight with coordinates
`a_(j+1) - a_1`, so the monomials of distinct weights are a basis. -/
theorem weightLaurent_groupAlgebra :
    ∃ e : WeightLaurent K n ≃ₐ[K] AddMonoidAlgebra K (Fin n → ℤ), ∀ a : Exponent n,
      e (Submodule.Quotient.mk (mon a)) = AddMonoidAlgebra.single (fun j => a j.succ - a 0) 1 :=
  ⟨weightLaurentEquiv, weightLaurentEquiv_mon⟩

end DAHA.TypeA.WeightLaurentSanity
