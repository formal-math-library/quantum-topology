import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Hopf.NicholsTwo

/-!
# Two Hopf algebras in which clasp forms can be computed

* Nichols' algebra `E(2)`, where `Δ x = x ⊗ c + 1 ⊗ x`: the adjoint action of `c` and of `x`, and
  the invariance of the coordinate along `x y`.
* The group algebra of `ℤ/3` with the two-tensor `1 ⊗ 1 + g ⊗ g`.
-/

namespace ComplementaryLemmas.ClaspExamples

open HopfAlgebra Hopf TensorProduct

section NicholsTwo

open NicholsTwo

variable {k : Type*} [CommRing k]

/-- The element `c` acts on `E(2)` by conjugation. -/
theorem adjoint_c (a : NicholsTwo k) : adjoint k c a = c * a * c := by
  simp [adjoint_apply, adjointAux_tmul]

/-- The element `x` acts on `E(2)` by `a ↦ (x a - a x) c`. -/
theorem adjoint_x (a : NicholsTwo k) : adjoint k x a = (x * a - a * x) * c := by
  simp [adjoint_apply, adjointAux_tmul, sub_mul, mul_assoc]

/-- The coordinate along `x y` is invariant under the adjoint action of `E(2)`. -/
theorem isAdInvariant_coeffXYLin : IsAdInvariant k (coeffXYLin : NicholsTwo k →ₗ[k] k) := by
  intro a b
  rw [adjoint_apply, comul_apply a]
  simp [adjointAux_tmul]
  ring

end NicholsTwo

section CyclicThree

open CyclicThree

variable {k : Type*} [CommRing k]

/-- Each element of the group algebra of `ℤ/3` is a combination of `1`, `g` and `g²`. -/
theorem exists_eq_smul_add (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    ∃ p q r : k, x = p • 1 + q • gen k + r • gen k ^ 2 := by
  rw [← basis_one_eq_one k, ← basis_ofAdd_two k, ← basis_ofAdd_one k]
  let b := MonoidAlgebra.basis (Multiplicative (ZMod 3)) k
  refine ⟨b.repr x 1, b.repr x (Multiplicative.ofAdd 1), b.repr x (Multiplicative.ofAdd 2), ?_⟩
  exact (b.sum_repr x).symm.trans
    (Fin.sum_univ_three fun i : Fin 3 => b.repr x (Multiplicative.ofAdd (i : ZMod 3)) •
      b (Multiplicative.ofAdd (i : ZMod 3)))

/-- For `R = 1 ⊗ 1 + g ⊗ g` the two-tensor `(S ⊗ id)(R₂₁ R)` is `1 ⊗ 1 + 2 g² ⊗ g + g ⊗ g²`. -/
theorem rTensor_antipode_one_add_gen :
    (antipode k).rTensor _ (TensorProduct.comm k _ _ (1 ⊗ₜ[k] 1 + gen k ⊗ₜ[k] gen k) *
        (1 ⊗ₜ[k] 1 + gen k ⊗ₜ[k] gen k)) =
      1 ⊗ₜ[k] 1 + ((2 : k) • gen k ^ 2) ⊗ₜ[k] gen k + gen k ⊗ₜ[k] (gen k ^ 2) := by
  have hS : antipode k (gen k) = gen k ^ 2 :=
    antipode_eq_sq (isGroupLikeElem_gen k) (gen_pow_three k)
  have hS2 : antipode k (gen k * gen k) = gen k := by
    rw [antipode_mul_antidistrib, hS, ← pow_add, pow_succ, gen_pow_three, one_mul]
  simp only [map_add, TensorProduct.comm_tmul, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, hS, hS2,
    antipode_one, two_smul, TensorProduct.add_tmul, pow_two]
  abel

end CyclicThree

end ComplementaryLemmas.ClaspExamples
