import Canon.Algebra.Vertex.FreeField.Basic

/-!
# The even states of the Majorana fermion and of the Ramond sector of the Ising model

The even states of a sector are those that the fermion parity fixes. The Ramond states of the Ising
model are the tensors that the parity of each factor fixes.
-/

open TensorProduct MajoranaFermion FermionSector

noncomputable section

namespace ComplementaryLemmas.IsingRamond

/-- The fermion parity squares to one. -/
theorem parity_parity (s : FermionSector) (v : SectorSpace s) : parity s (parity s v) = v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change (Submodule.Quotient.mk (CliffordAlgebra.involute (CliffordAlgebra.involute x)) :
    SectorSpace s) = Submodule.Quotient.mk x
  rw [CliffordAlgebra.involute_involute]

/-- The even states are those that the parity fixes. -/
theorem mem_evenStates {s : FermionSector} {v : SectorSpace s} :
    v ∈ evenStates s ↔ parity s v = v := by
  rw [evenStates, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- The projection to the even states. -/
def evenPart (s : FermionSector) : SectorSpace s →ₗ[ℂ] evenStates s :=
  LinearMap.codRestrict _ ((2⁻¹ : ℂ) • (LinearMap.id + parity s)) fun v => by
    rw [mem_evenStates, LinearMap.smul_apply, map_smul, LinearMap.add_apply, map_add,
      LinearMap.id_apply, parity_parity, add_comm]

/-- The Ramond states of the Ising model are those that are even under the parity of each factor. -/
theorem mem_ramondEvenStates {t : SectorSpace ramond ⊗[ℂ] SectorSpace ramond} :
    t ∈ ramondEvenStates ↔ LinearMap.rTensor _ (parity ramond) t = t ∧
      LinearMap.lTensor _ (parity ramond) t = t := by
  constructor
  · rintro ⟨u, rfl⟩
    induction u with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, and_self]
    | tmul v w =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        Submodule.subtype_apply]
      rw [mem_evenStates.1 v.2, mem_evenStates.1 w.2]
      exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨TensorProduct.map (evenPart ramond) (evenPart ramond) t, ?_⟩
    have h3 : (evenStates ramond).subtype ∘ₗ evenPart ramond =
      (2⁻¹ : ℂ) • (LinearMap.id + parity ramond) := rfl
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, h3, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, LinearMap.lTensor_smul, LinearMap.lTensor_add, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.add_apply, h2, LinearMap.id_apply, map_smul, map_add,
      LinearMap.rTensor_smul, LinearMap.rTensor_add, LinearMap.rTensor_id, LinearMap.smul_apply,
      LinearMap.add_apply, h1, LinearMap.id_apply]
    module

end ComplementaryLemmas.IsingRamond
