/-
The operators of the holonomies of the edges for a system of legs.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.FirstOrder
import Canon.Lemmas.DefectTQFT.FockRosly.LegSystem

/-!
# Operators of holonomies

An entry of the holonomy of an edge is the sum, over a basis, of the products of an operator of
the source leg and one of the target leg, the leg that is first at a common vertex standing
first. The definition does not depend on the basis.

## Main definitions

* `DefectTQFT.FockRosly.holonomyOp`: the operators of the entries of the holonomy of an edge.

## Main results

* `DefectTQFT.FockRosly.holonomyOp_tmul`: their values, in every basis.
-/

open PowerSeries CategoryTheory TensorProduct QuantumGroup QuantumGroup.HadicWeightRep
  Combinatorics Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

section Split

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

variable (R M) in
/-- An entry, split at the identity into a pair of entries. -/
def splitEntry : Module.Dual R M ⊗[R] M →ₗ[R]
    (Module.Dual R M ⊗[R] M) ⊗[R] (Module.Dual R M ⊗[R] M) :=
  (TensorProduct.tensorTensorTensorComm R (Module.Dual R M) (Module.Dual R M) M M).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.comm R M M).toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R (Module.Dual R M) M
        (Module.Dual R M) M).toLinearMap ∘ₗ
        TensorProduct.mk R (Module.Dual R M ⊗[R] M) (Module.Dual R M ⊗[R] M)
          ((dualTensorHomEquiv R M M).symm LinearMap.id)

/-- The splitting of an entry in a basis. -/
theorem splitEntry_tmul {J : Type*} [Fintype J] (b : Module.Basis J R M) (φ : Module.Dual R M)
    (v : M) : splitEntry R M (φ ⊗ₜ[R] v) = ∑ k, (b.coord k ⊗ₜ[R] v) ⊗ₜ[R] (φ ⊗ₜ[R] b k) := by
  have hid : (dualTensorHomEquiv R M M).symm LinearMap.id = ∑ k, b.coord k ⊗ₜ[R] b k := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    rw [map_sum, LinearMap.sum_apply]
    simp [b.sum_repr]
  simp only [splitEntry, LinearMap.comp_apply, hid, map_sum, LinearMap.sum_apply,
    TensorProduct.mk_apply,
    LinearEquiv.coe_coe, tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq, comm_tmul]

end Split

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
  {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
  (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N)

open scoped Classical in
/-- **The operators of the entries of the holonomy of an edge**, given by the half-edge at its
source: the leg that comes first at a common vertex stands first. -/
def holonomyOp (e : H) (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N :=
  (if Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) then
      mulMap (op (Γ.edgeEnd e false) W) (op (Γ.edgeEnd e true) W)
    else mulMap (op (Γ.edgeEnd e true) W) (op (Γ.edgeEnd e false) W) ∘ₗ
      (TensorProduct.comm ℂ⟦X⟧ (EntryPair W) (EntryPair W)).toLinearMap) ∘ₗ
    splitEntry ℂ⟦X⟧ W.M

open scoped Classical in
/-- **The operator of an entry, in any basis.** -/
theorem holonomyOp_tmul (e : H) (W : HadicWeightRep Λ B α) {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ⟦X⟧ W.M) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    holonomyOp Γ op e W (φ ⊗ₜ[ℂ⟦X⟧] v) = ∑ k,
      if Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) then
        op (Γ.edgeEnd e false) W (b.coord k ⊗ₜ[ℂ⟦X⟧] v) *
          op (Γ.edgeEnd e true) W (φ ⊗ₜ[ℂ⟦X⟧] b k)
      else op (Γ.edgeEnd e true) W (φ ⊗ₜ[ℂ⟦X⟧] b k) *
        op (Γ.edgeEnd e false) W (b.coord k ⊗ₜ[ℂ⟦X⟧] v) := by
  rw [holonomyOp, LinearMap.comp_apply, splitEntry_tmul b, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> rfl

end DefectTQFT.FockRosly
