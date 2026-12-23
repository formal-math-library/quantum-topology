/-
The pivotal structure on the finite-dimensional representations of a Hopf algebra that a
pivotal element determines.
-/
import Canon.Hopf.FDRep.Dual
import Canon.TensorCat.Pivotal
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.FDRepDual

/-!
# The pivotal structure of a pivotal element

Let `A` be a Hopf algebra over a field `k` with antipode `S` and let `g` be a pivotal element of
`A`: a group-like element with `S (S x) = g x g⁻¹` (`Hopf.IsPivotalElem`). Then every
finite-dimensional representation `M` of `A` is isomorphic to its double dual by
`m ↦ (φ ↦ φ (g • m))`, and these isomorphisms form a pivotal structure on `Hopf.FDRep k A`,
`Hopf.FDRep.pivotalCategory`. For an involutory Hopf algebra `g = 1` is pivotal and the
isomorphism is the canonical identification of a finite-dimensional space with its double
dual.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The isomorphism of representations from `M` to its double dual that a pivotal element `g`
determines: `m ↦ (φ ↦ φ (g • m))`, the action of `g`, whose inverse is the action of the antipode
of `g`, followed by the canonical map to the double dual. -/
noncomputable def pivotalIso (hg : IsPivotalElem k g) (M : FDRep k A) :
    M ≅ ((Mᘁ : FDRep k A)ᘁ : FDRep k A) :=
  isoOfLinearEquiv
    ((LinearEquiv.ofLinearMap (M.ρ g) (M.ρ (antipode k g))
      (by rw [← Module.End.mul_eq_comp, ← map_mul, hg.mul_antipode_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, hg.antipode_mul_cancel, map_one]; rfl) :
        M.V ≃ₗ[k] M.V).trans (Module.evalEquiv k M.V) :
      M.V ≃ₗ[k] Module.Dual k (Module.Dual k M.V))
    (hg.isRepHom_dualEval M.ρ)

/-- The isomorphisms to the double dual that a pivotal element determines are natural. -/
theorem pivotalIso_hom_naturality (hg : IsPivotalElem k g) {M N : FDRep k A} (f : M ⟶ N) :
    f ≫ (pivotalIso hg N).hom =
      (pivotalIso hg M).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply hom_ext
  rw [comp_val, comp_val, rightAdjointMate_val, rightAdjointMate_val]
  refine LinearMap.ext fun m => LinearMap.ext fun (φ : Module.Dual k N.V) => ?_
  exact congrArg φ (f.2.apply _ m).symm

/-- The isomorphisms to the double dual that a pivotal element determines are compatible with
the tensor product, because a pivotal element is group-like. -/
theorem pivotalIso_hom_tensor (hg : IsPivotalElem k g) (X Y : FDRep k A) :
    (pivotalIso hg (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
      (pivotalIso hg X).hom ⊗ₘ (pivotalIso hg Y).hom := by
  rw [doubleDualTensorHom, ← Category.assoc, ← Iso.eq_comp_inv]
  apply hom_ext
  rw [comp_val, comp_val, rightAdjointMate_val, rightDualTensorIso_inv_val,
    rightDualTensorIso_inv_val]
  refine TensorProduct.ext' fun x y => LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul ψ φ =>
    have h := LinearMap.congr_fun
      (tensorRep_of_isGroupLikeElem X.ρ Y.ρ hg.isGroupLikeElem) (x ⊗ₜ[k] y)
    change (TensorProduct.dualDistrib k X.V Y.V (φ ⊗ₜ[k] ψ)) ((X ⊗ Y).ρ _ (x ⊗ₜ[k] y)) =
      (show Module.Dual k Y.V from ψ) (Y.ρ _ y) * (show Module.Dual k X.V from φ) (X.ρ _ x)
    exact (congrArg (TensorProduct.dualDistrib k X.V Y.V (φ ⊗ₜ[k] ψ)) h).trans
      ((TensorProduct.dualDistrib_apply _ _ _ _).trans (mul_comm _ _))
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The pivotal structure on the category of finite-dimensional representations of a Hopf
algebra `A` determined by a pivotal element `g` of `A` (a group-like element with
`S (S x) = g x g⁻¹`): the isomorphism from a representation `M` to its double dual sends `m` to
the functional `φ ↦ φ (g • m)` on the dual of `M`. If `A` is finite-dimensional, every pivotal
structure on this category is the one of exactly one pivotal element
(`Hopf.FDRep.bijective_pivotalCategory`). When the antipode is an involution, `g = 1` is pivotal and
this is the canonical identification of `M` with its double dual. It is spherical exactly when `g`
is a spherical element `w` of the source, by `Hopf.FDRep.isSpherical_pivotalCategory_iff`, and the
trace of `θ` is then the trace of the linear map `θ w`, by `Hopf.FDRep.leftTrace_pivotalCategory`.

See more: barrett-westbury-pl-invariants p.24
See more: barrett-westbury-pl-invariants p.25
Convention: `g` is only required to be a pivotal element; the trace condition of a spherical Hopf algebra is not assumed, and holds exactly when this pivotal structure is spherical. -/
@[instance_reducible]
noncomputable def pivotalCategory (hg : IsPivotalElem k g) : PivotalCategoryB (FDRep k A) where
  pivotalIso := pivotalIso hg
  pivotalIso_naturality := pivotalIso_hom_naturality hg
  pivotalIso_tensor := pivotalIso_hom_tensor hg

end FDRep

end Hopf
