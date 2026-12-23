/-
The identification of the values of the state sum theory with tensor powers along orderings of
the components, at the empty manifold and at a disjoint union.
-/
import Canon.Lemmas.Bordism.StateSumTQFT
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The state sum theory along orderings of the components

The state sum theory of a commutative Frobenius algebra `A` sends a closed one-manifold `S` to
the tensor power of `A` over the components of `S`.  An ordering of the `p` components
identifies this with the `p`-th tensor power.  These identifications are compatible with the
unit and the tensor comparison of the theory: at the empty manifold the identification carries
the unit comparison to the identification of the scalars with the zeroth tensor power, and at a
disjoint union, ordered by the components of the first summand followed by those of the
second, it is the tensor product of the identifications of the summands.
-/

open scoped TensorProduct
open PiTensorProduct CategoryTheory MonoidalCategory

universe u

namespace BordismB

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- At the empty manifold, the reindexing along the ordering of its components, of which there
are none, is compatible with the unit comparison of the state sum theory: it sends the image of
a scalar to the same scalar in the zeroth tensor power. -/
theorem reindex_symm_comp_stateSumUnitEquiv
    (o : Fin 0 ≃ ConnectedComponents (𝟙_ (ClosedOrientedManifold 1)).carrier) :
    (reindex k (fun _ => A) o).symm.toLinearMap ∘ₗ (stateSumUnitEquiv k A).toLinearMap =
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [stateSumUnitEquiv_apply, one_smul, reindex_symm, reindex_tprod,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul]
  exact congrArg _ (funext fun i => isEmptyElim i)

/-- The reindexing along the orderings of the components is compatible with the tensor
comparison of the state sum theory and the concatenation of tensor powers: for an ordering of
the components of a disjoint union which lists those of the first summand and then those of
the second, it is the tensor product of the reindexings of the summands. -/
theorem reindex_symm_comp_stateSumTensorEquiv (S S' : ClosedOrientedManifold 1) {p p' : ℕ}
    (o : Fin p ≃ ConnectedComponents S.carrier) (o' : Fin p' ≃ ConnectedComponents S'.carrier)
    (o'' : Fin (p + p') ≃ ConnectedComponents (S ⊗ S').carrier)
    (h : ∀ i, o'' (Fin.castAdd p' i) = continuous_inl.connectedComponentsMap (o i))
    (h' : ∀ j, o'' (Fin.natAdd p j) = continuous_inr.connectedComponentsMap (o' j)) :
    (reindex k (fun _ => A) o'').symm.toLinearMap ∘ₗ (stateSumTensorEquiv k A S S').toLinearMap =
      TensorPower.mulEquiv.toLinearMap ∘ₗ
        TensorProduct.map (reindex k (fun _ => A) o).symm.toLinearMap
          (reindex k (fun _ => A) o').symm.toLinearMap := by
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun a =>
    PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)))
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
    TensorProduct.mk_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.map_tmul]
  rw [stateSumTensorEquiv_tprod, reindex_symm, reindex_symm, reindex_symm, reindex_tprod,
    reindex_tprod]
  have e1 : reindex k (fun _ => A) o''.symm (PiTensorProduct.tprod k fun c =>
      Sum.elim a b (ConnectedComponents.equivSum S.carrier S'.carrier c)) =
        PiTensorProduct.tprod k fun i =>
          Sum.elim a b (ConnectedComponents.equivSum S.carrier S'.carrier (o'' i)) :=
    reindex_tprod _ _
  have e2 : TensorPower.mulEquiv (PiTensorProduct.tprod k (fun i => a (o i)) ⊗ₜ[k]
      PiTensorProduct.tprod k fun i => b (o' i)) =
        PiTensorProduct.tprod k (Fin.append (fun i => a (o i)) fun i => b (o' i)) :=
    TensorPower.tprod_mul_tprod k _ _
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine congrArg _ (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left, h]
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (o i)
    rw [← hx]
    exact congrArg (Sum.elim a b) (ConnectedComponents.equivSum_mk_inl x)
  · rw [Fin.append_right, h']
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (o' j)
    rw [← hy]
    exact congrArg (Sum.elim a b) (ConnectedComponents.equivSum_mk_inr y)

end BordismB
