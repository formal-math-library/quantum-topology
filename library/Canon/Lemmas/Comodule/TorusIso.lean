/-
A representation of a diagonalisable group is determined by the dimensions of its weight spaces.
-/
import Canon.Lemmas.Comodule.Exact
import Canon.Lemmas.Comodule.WeightDecomposition

/-!
# Representations of diagonalisable groups up to isomorphism

Two finite-dimensional comodules over a group algebra `k[X]`, for instance two representations of
a torus, are isomorphic as soon as each character has the same multiplicity in both.

## Main results

* `FDComod.nonempty_iso_of_finrank_weightSpace_eq`: the criterion.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} [Field k] {X : Type v} [AddCommMonoid X]

/-- The weight spaces of a comodule over a group algebra decompose it. -/
theorem isInternal_weightSpace [DecidableEq X] (M : FDComod k (AddMonoidAlgebra k X)) :
    DirectSum.IsInternal (weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace _ M) (iSup_weightSpace _ M)

/-- Representations of a diagonalisable group with the same multiplicity of every character are
isomorphic. -/
theorem nonempty_iso_of_finrank_weightSpace_eq (M N : FDComod k (AddMonoidAlgebra k X))
    (h : ∀ χ, Module.finrank k (weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) M χ) =
      Module.finrank k (weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) N χ)) :
    Nonempty (M ≅ N) := by
  classical
  let bM := (isInternal_weightSpace M).collectedBasis fun χ ↦ Module.finBasis k _
  let bN := (isInternal_weightSpace N).collectedBasis fun χ ↦ (Module.finBasisOfFinrankEq k _ (h χ).symm)
  let e := bM.equiv bN (Equiv.refl _)
  have hcoact : ∀ {P : FDComod k (AddMonoidAlgebra k X)} {χ : X} {v : P},
      v ∈ weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) P χ →
        P.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 := fun {P χ v} hv ↦ by
    have hid : (BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap = LinearMap.id := rfl
    rw [mem_weightSpace, hid, LinearMap.lTensor_id] at hv
    exact hv
  refine ⟨isoOfBijective (ofHom e.toLinearMap (bM.ext fun i ↦ ?_)) e.bijective⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hcoact ((isInternal_weightSpace M).collectedBasis_mem _ i), LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
  exact hcoact ((isInternal_weightSpace N).collectedBasis_mem _ i)

end FDComod
