/-
The Fox derivatives among the derivations of the group ring of a free group.
-/
import Canon.Algebra.MonoidAlgebra.FoxDerivation
import Canon.Lemmas.Alexander.FoxCalculus

/-!
# Fox derivatives and derivations

The derivations of the integral group ring `ℤ[F]` of a free group, for the left regular action and
the action from the right through the augmentation, form a free right module, and the Fox
derivatives `∂/∂x_j` are its basis.  The derivative `∂/∂x_j` is the derivation that is `1` on `x_j`
and zero on the other generators.

## Main results

* `FreeGroup.eq_foxDerivativeB_iff`: the Fox derivative by its values on the generators.
* `FreeGroup.mem_foxDerivationSubmodule_iff_existsUnique`: the derivations are the right linear
  combinations of the Fox derivatives, with unique coefficients.
-/

open MonoidAlgebra

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- **The Fox derivative is a derivation with given values.**  The Fox derivative `∂/∂x_j` is the
one derivation `D` of the integral group ring of the free group, `D (u v) = ε(v) D u + u D v`, that
takes the value `1` on the generator `x_j` and `0` on all other generators. -/
theorem eq_foxDerivativeB_iff (j : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α)) :
    D = foxDerivativeB j ↔ D ∈ foxDerivationSubmodule ℤ (FreeGroup α) ∧
      ∀ a, D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) = if a = j then 1 else 0 := by
  constructor
  · rintro rfl
    exact ⟨foxDerivative_mul j, foxDerivative_of_of j⟩
  · rintro ⟨hD, h⟩
    refine eq_foxDerivative_of_mul j D (fun u v ↦ ?_) h
    rw [_root_.map_mul, hD, sum_coeff_of, one_smul]

/-- **The Fox derivatives are a basis of the derivations.**  A linear map `D` of the integral group
ring of the free group on finitely many generators to itself is a derivation,
`D (u v) = ε(v) D u + u D v`, exactly if it is a right linear combination `∑_j (∂/∂x_j) w_j` of the
Fox derivatives with unique coefficients `w_j` in the group ring. -/
theorem mem_foxDerivationSubmodule_iff_existsUnique [Fintype α]
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α)) :
    D ∈ foxDerivationSubmodule ℤ (FreeGroup α) ↔
      ∃! w : α → MonoidAlgebra ℤ (FreeGroup α), ∀ u, D u = ∑ j, foxDerivativeB j u * w j := by
  constructor
  · intro hD
    refine ⟨fun j ↦ D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)), fun u ↦ ?_,
      fun w hw ↦ funext fun j ↦ ?_⟩
    · refine eq_sum_foxDerivative_mul D (fun a b ↦ ?_) u
      rw [_root_.map_mul, hD, sum_coeff_of, one_smul]
    · rw [hw]
      exact (sum_foxDerivative_smul_of w j).symm
  · rintro ⟨w, hw, -⟩ u v
    rw [hw, hw, hw, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [foxDerivative_mul, add_mul, smul_mul_assoc, mul_assoc]

end FreeGroup
