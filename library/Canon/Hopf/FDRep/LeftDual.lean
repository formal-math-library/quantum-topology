/-
Rigidity of the finite-dimensional representations of a Hopf algebra with bijective antipode.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.RepCoevaluation

/-!
# Rigidity of finite-dimensional representations

When the antipode `S` of a Hopf algebra `A` over a field is bijective, every object `M` of
`Hopf.FDRep k A` also has the dual `M*` on which `a` acts as the transpose of `S⁻¹ a`, with
evaluation `M ⊗ M* → k`: Mathlib's left dual `ᘁM`.  With the dual by `S` (Mathlib's right dual
`Mᘁ`) this makes the category rigid, `FDRep.rigidCategory`.  Bijectivity is a `Fact`; it is an
instance for finite-dimensional `A`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The antipode of a finite-dimensional Hopf algebra is bijective. -/
instance fact_bijective_antipode [FiniteDimensional k A] :
    Fact (Function.Bijective (HopfAlgebra.antipode k (A := A))) :=
  ⟨antipode_bijective k A⟩

variable [hS : Fact (Function.Bijective (HopfAlgebra.antipode k (A := A)))]

/-- The inverse of the antipode of `A`, as a linear equivalence. -/
noncomputable def antipodeEquiv : A ≃ₗ[k] A :=
  LinearEquiv.ofBijective (HopfAlgebra.antipode k) hS.out

/-- The dual of `M` on which `a` acts as the transpose of the action of `S⁻¹ a`. -/
noncomputable def inverseDual (M : FDRep k A) : FDRep k A where
  V := Module.Dual k M.V
  ρ := leftDualRep (T := (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
    (fun x => antipodeEquiv.symm_apply_apply x) (fun x => antipodeEquiv.apply_symm_apply x) M.ρ

/-- The rigid structure on finite-dimensional representations when the antipode `S` is bijective,
which is part (ii) of the corollary: to the duals `M*` of part (i), with `a` acting as the
transpose of `S a` and evaluation `φ ⊗ m ↦ φ m` on `M* ⊗ M`, which exist for every antipode
(`FDRep.instRightRigidCategory`) and are used here unchanged, it adds the duals `M°` with `a`
acting as the transpose of `S⁻¹ a` and evaluation `m ⊗ φ ↦ φ m` on `M ⊗ M°`; both have the
coevaluation of vector spaces.  Thus tensoring on the left with `M*` is left adjoint and tensoring
on the left with `M°` is right adjoint to tensoring on the left with `M`.  The two actions on the
dual spaces are the only ones for which the evaluations are morphisms
(`Hopf.FDRep.isRepHom_evaluation_iff`).

See more: egno-tensor-categories p.112
See more: khovanov-functor-valued-tangles p.58
Convention: this is part (ii) only, whose hypothesis is that S is invertible, on any field and finite-dimensional objects; part (i) needs none and is `FDRep.instRightRigidCategory`; V* by S is Mathlib's right dual Vᘁ (EGNO's left dual) and V° by the inverse is ᘁV (EGNO's right dual). -/
@[instance_reducible]
noncomputable def rigidCategory : RigidCategory (FDRep k A) where
  toRightRigidCategory := instRightRigidCategory
  toLeftRigidCategory :=
    { leftDual M :=
        { leftDual := inverseDual M
          exact :=
            { coevaluation' := ⟨coevaluationFlip k M.V, isRepHom_coevaluationFlip (T := (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
                (fun x => antipodeEquiv.symm_apply_apply x) (fun x => antipodeEquiv.apply_symm_apply x) M.ρ⟩
              evaluation' := ⟨contractFlip k M.V, isRepHom_contractFlip (T := (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
                (fun x => antipodeEquiv.symm_apply_apply x) (fun x => antipodeEquiv.apply_symm_apply x) M.ρ⟩
              coevaluation_evaluation' := hom_ext contractFlip_assoc_coevaluationFlip
              evaluation_coevaluation' := hom_ext contractFlip_assoc_coevaluationFlip' } } }

end FDRep

end Hopf
