/-
Duals in the category of finite-dimensional representations of a Hopf algebra over a field.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.RepCoevaluation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of finite-dimensional representations of a Hopf algebra

For a Hopf algebra `A` over a field `k` with antipode `S`, every object `M` of `Hopf.FDRep k A`
has a dual object: the dual vector space, on which `a` acts as the transpose of the action of
`S a` on `M` (`Hopf.dualRep`). The evaluation `M* ⊗ M → k` and the coevaluation `k → M ⊗ M*` of
vector spaces are morphisms of representations, and make `Hopf.FDRep k A` a right rigid
monoidal category in Mathlib's sense.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The contraction `M* ⊗ M → k`, `φ ⊗ m ↦ φ m`, which is the linear map that the bilinear map
`(φ, m) ↦ φ m` induces, is a homomorphism from the tensor product of the dual representation of
`M` with `M` to the trivial representation. -/
theorem evaluation_isRepHom (M : FDRep k A) :
    IsRepHom (tensorRep (dualRep M.ρ) M.ρ) (trivialRep k A)
      (TensorProduct.lift (LinearMap.id : Module.Dual k M.V →ₗ[k] M.V →ₗ[k] k)) :=
  isRepHom_contractLeft M.ρ

/-- The zigzag identity on the dual space: coevaluation on the right of `M*`, then contraction
on the left, is the identity of `M*` up to the unit isomorphisms of vector spaces. -/
theorem coevaluation_evaluation (M : FDRep k A) :
    (TensorProduct.lift (LinearMap.id : Module.Dual k M.V →ₗ[k] M.V →ₗ[k] k)).rTensor
          (Module.Dual k M.V) ∘ₗ
        (TensorProduct.assoc k (Module.Dual k M.V) M.V (Module.Dual k M.V)).symm.toLinearMap ∘ₗ
          (_root_.coevaluation k M.V).lTensor (Module.Dual k M.V) =
      (TensorProduct.lid k (Module.Dual k M.V)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid k (Module.Dual k M.V)).toLinearMap :=
  contractLeft_assoc_coevaluation k M.V

/-- The zigzag identity on `M`: coevaluation on the left of `M`, then contraction on the right,
is the identity of `M` up to the unit isomorphisms of vector spaces. -/
theorem evaluation_coevaluation (M : FDRep k A) :
    (TensorProduct.lift (LinearMap.id : Module.Dual k M.V →ₗ[k] M.V →ₗ[k] k)).lTensor M.V ∘ₗ
        (TensorProduct.assoc k M.V (Module.Dual k M.V) M.V).toLinearMap ∘ₗ
          (_root_.coevaluation k M.V).rTensor M.V =
      (TensorProduct.rid k M.V).symm.toLinearMap ∘ₗ (TensorProduct.lid k M.V).toLinearMap :=
  contractLeft_assoc_coevaluation' k M.V

/-- Duals in the monoidal category of finite-dimensional representations of a Hopf algebra `A`
with antipode `S`: the dual of `M` is the dual vector space `M*` with the action
`(a • φ) m = φ (S a • m)` of `Hopf.dualRep`; the evaluation is `φ ⊗ m ↦ φ m` on `M* ⊗ M` and the
coevaluation sends `1` to `∑ bᵢ ⊗ bᵢ*` in `M ⊗ M*`. This is Mathlib's right dual of `M`, with
evaluation on `M* ⊗ M`: the object that Etingof, Gelaki, Nikshych and Ostrik call the left dual
of `M`. -/
noncomputable instance instRightRigidCategory : RightRigidCategory (FDRep k A) where
  rightDual M :=
    { rightDual := { V := Module.Dual k M.V, ρ := dualRep M.ρ }
      exact :=
        { coevaluation' := ⟨_root_.coevaluation k M.V, isRepHom_coevaluation M.ρ⟩
          evaluation' := ⟨TensorProduct.lift LinearMap.id, evaluation_isRepHom M⟩
          coevaluation_evaluation' := hom_ext (coevaluation_evaluation M)
          evaluation_coevaluation' := hom_ext (evaluation_coevaluation M) } }

/-- The dual of a finite-dimensional representation `M` of a Hopf algebra, by name: the right
dual `Mᘁ`, which is the dual vector space with the action `Hopf.dualRep` of `M`. -/
noncomputable abbrev dual (M : FDRep k A) : FDRep k A :=
  Mᘁ

end FDRep

end Hopf
