/-
The space of linear maps between two comodules as a comodule.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Hopf.DualRepComodule

/-!
# The representation on linear maps

For representations `M` and `N` of an affine group scheme the linear maps `M → N` form a
representation, the tensor product of the dual of `M` with `N`. The Lie algebra acts on it by
commutators.

## Main results

* `FDComod.exists_homComodule`: this representation, with the action of the Lie algebra.
-/

noncomputable section

open scoped TensorProduct

open HopfAlgebra

universe u v

namespace FDComod

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The Lie algebra acts on a tensor product of representations by the Leibniz rule. -/
theorem lieAction_tensorObj (M N : FDComod k H) (ξ : PointDerivation k H) :
    (tensorObj M N).lieAction ξ = (M.lieAction ξ).rTensor N + (N.lieAction ξ).lTensor M :=
  AffineGroup.infinitesimalAction_tensorObj M N (PointDerivation.toLieAlgebra ξ)

/-- The linear maps between two representations form a representation on which the Lie algebra
acts by commutators. -/
theorem exists_homComodule (M N : FDComod k H) :
    ∃ (K : FDComod k H) (Φ : K.carrier ≃ₗ[k] (M →ₗ[k] N)), ∀ (ξ : PointDerivation k H) (x : K),
      Φ (K.lieAction ξ x) = N.lieAction ξ ∘ₗ Φ x - Φ x ∘ₗ M.lieAction ξ := by
  let b := Module.finBasis k M
  let c := coeff M b
  have hc : IsComatrix (k := k) c := isComatrix_coeff M b
  let D := ofMatrix (fun i j => antipode k (c j i)) hc.transpose_antipode
  let e : (Fin (Module.finrank k M) → k) ≃ₗ[k] Module.Dual k M :=
    (Pi.basisFun k (Fin (Module.finrank k M))).toDualEquiv ≪≫ₗ b.equivFun.dualMap
  refine ⟨tensorObj D N,
    TensorProduct.congr e (LinearEquiv.refl k N) ≪≫ₗ dualTensorHomEquiv k M N, fun ξ x => ?_⟩
  rw [lieAction_tensorObj]
  have hanti : PointDerivation.toForm k H ξ ∘ₗ antipode k = -PointDerivation.toForm k H ξ :=
    LinearMap.ext fun a => PointDerivation.toForm_antipode ξ a
  have hdual : ∀ (f : Fin (Module.finrank k M) → k) (m : M),
      e (D.lieAction ξ f) m = -e f (M.lieAction ξ m) := by
    intro f m
    have hiso : b.equivFun (act (PointDerivation.toForm k H ξ) M m) =
        act (PointDerivation.toForm k H ξ) (ofMatrix c hc) (b.equivFun m) :=
      LinearMap.congr_fun (act_comm _ (isoOfMatrix M b).hom) m
    have h := toDual_act_transpose_antipode hc (PointDerivation.toForm k H ξ) f (b.equivFun m)
    rw [hanti] at h
    change (Pi.basisFun k (Fin (Module.finrank k M))).toDual
      (act (PointDerivation.toForm k H ξ) D f) (b.equivFun m) =
        -((Pi.basisFun k (Fin (Module.finrank k M))).toDual f
          (b.equivFun (act (PointDerivation.toForm k H ξ) M m)))
    rw [hiso]
    refine h.trans ?_
    rw [← neg_one_smul k (PointDerivation.toForm k H ξ), act_smul, LinearMap.smul_apply,
      map_smul, neg_one_smul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy, LinearMap.comp_add, LinearMap.add_comp]
    abel
  | tmul f n =>
    refine LinearMap.ext fun m => ?_
    have hΦ : ∀ y, dualTensorHomEquiv k M N y = dualTensorHom k M N y := fun y => rfl
    simp only [hΦ, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      dualTensorHom_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_smul, hdual, neg_smul]
    abel

end FDComod
