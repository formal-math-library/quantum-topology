import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Signs, permutations and state-operator maps of open-closed theories in two dimensions

What the axioms and the algebraic forms of a two-dimensional open-closed topological field theory
share.

* `OpenClosedTFT.koszulSign σ d`: the sign of a permutation of states of degrees `d`.
* `Equiv.Perm.IsStringAdmissible`: the permutations of string boundaries which the permutation
  symmetry axiom allows.
* `OpenClosedTFT.stateOperator`, `OpenClosedTFT.boundaryStateOperator`: multiplication by a
  state, for a bulk product and for a family of boundary products.
-/

noncomputable section

universe u v w

namespace OpenClosedTFT

/-- The Koszul sign of listing states of degrees `d` in the order `σ`, the new slot `i` holding
the state of the old slot `σ i`: the product of `(-1) ^ (d p * d q)` over the pairs `p < q` of old
slots whose order is reversed.  The sign of the inverse convention, where the state of slot `p`
moves to slot `σ p`, is `koszulSign σ⁻¹ d`. -/
def koszulSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ZMod 2) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1),
    (-1) ^ (d p.1 * d p.2).val

end OpenClosedTFT

/-- An admissible permutation of `n` slots, `isOpen` marking the open ones: a permutation which
fixes every open slot, or, if `cyclicOK` holds, one which fixes every closed slot and shifts the
open slots cyclically in the order of the enumeration.  Admissibility reads these marks alone:
"cyclic" refers to the enumeration, which need not be the order in which segments are met along
the boundary of a surface. -/
def Equiv.Perm.IsStringAdmissible {n : ℕ} (isOpen : Fin n → Bool) (cyclicOK : Prop)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, isOpen i → σ i = i) ∨ (cyclicOK ∧ (∀ i, isOpen i = false → σ i = i) ∧
    ∃ k, ∀ i, isOpen i → (Finset.univ.filter fun j => isOpen j ∧ j < σ i).card =
      ((Finset.univ.filter fun j => isOpen j ∧ j < i).card + k) %
        (Finset.univ.filter fun j => isOpen j).card)

namespace OpenClosedTFT

section StateOperator

variable {M : Type v} [AddCommGroup M] [Module ℂ M] {L : Type w} {H : L → L → Type v}
  [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]

/-- The bulk state-operator correspondence `g(φ) = C(φ, ·)`. -/
def stateOperator (C : M →ₗ[ℂ] M →ₗ[ℂ] M) : M →ₗ[ℂ] Module.End ℂ M := C

/-- The boundary state-operator correspondence `g(cba)(ψ) = B(cba)(ψ, ·) : H_ba → H_ca`. -/
def boundaryStateOperator (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (c b a : L) :
    H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a := B c b a

end StateOperator

end OpenClosedTFT
