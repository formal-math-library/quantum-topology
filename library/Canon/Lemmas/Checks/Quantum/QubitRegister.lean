/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Quantum.PauliFactor

/-!
# The space of a register of qubits as a tensor power

Rowell and Wang (p. 21) write a bit string `x` as the basis state `|x⟩` of `(ℂ²)^{⊗n}`.

## Main results

* `Checks.existsUnique_tensorPower_equiv`: the space of a register is this tensor power, by the one
  isomorphism that takes `|x₁⟩ ⊗ … ⊗ |xₙ⟩` to `|x⟩`.
* `Checks.inner_toQubitSpace`: it respects the inner products.
-/

open Quantum PiTensorProduct Checks.PauliFactor
open scoped TensorProduct InnerProductSpace

namespace Checks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inner product of two product states is the product of the inner products of their
factors. -/
theorem inner_toQubitSpace (v w : ι → EuclideanSpace ℂ (ZMod 2)) :
    ⟪toQubitSpace ι (tprod ℂ v), toQubitSpace ι (tprod ℂ w)⟫_ℂ = ∏ i, ⟪v i, w i⟫_ℂ := by
  simp only [PiLp.inner_apply, toQubitSpace_tprod, RCLike.inner_apply, Fintype.prod_sum, map_prod,
    Finset.prod_mul_distrib]

/-- **Registers are tensor powers.**  Exactly one linear isomorphism from `(ℂ²)^{⊗n}` to the space
of `n` qubits takes the tensor product of the basis states of single bits to the basis state of the
bit string. -/
theorem existsUnique_tensorPower_equiv :
    ∃! e : (⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) ≃ₗ[ℂ] QubitSpace ι, ∀ x : ι → ZMod 2,
      e (tprod ℂ fun i => EuclideanSpace.single (x i) 1) = EuclideanSpace.single x 1 := by
  have h : ∀ x : ι → ZMod 2, toQubitSpace ι (tprod ℂ fun i => EuclideanSpace.single (x i) 1) =
      EuclideanSpace.single x 1 := fun x => by
    ext y
    rw [toQubitSpace_tprod]
    simp only [PiLp.single_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
      true_implies, funext_iff]
  refine ⟨toQubitSpace ι, h, fun e he => LinearEquiv.toLinearMap_injective ?_⟩
  refine (Basis.piTensorProduct fun _ : ι => (EuclideanSpace.basisFun (ZMod 2) ℂ).toBasis).ext
    fun x => ?_
  simpa [Basis.piTensorProduct_apply] using (he x).trans (h x).symm

end Checks
