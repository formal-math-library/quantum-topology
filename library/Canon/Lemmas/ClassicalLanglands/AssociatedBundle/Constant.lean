import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AssociatedBundle

/-!
# Constant sections of associated bundles

## Main results

* `ClassicalLanglands.one_tmul_mem_equivariantSections`: a fixed vector is a constant section.
* `HopfAlgebra.adjointCoact_of_isCocomm`: the tangent vectors of a commutative group are fixed.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Coalgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H]

namespace ClassicalLanglands

variable [Bialgebra k H] {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) (V : FDComod.{u, u} k H)

/-- A vector fixed by the group gives a constant equivariant section. -/
theorem one_tmul_mem_equivariantSections {v : V} (hv : V.coact v = v ⊗ₜ[k] (1 : H))
    (U : Y.Opens) :
    (1 : totalSections f π U) ⊗ₜ[k] v ∈ equivariantSections f π α hα V U := by
  change constTwist f π V U _ = actTwist f π α hα V U _
  have he : evalCoact f π V U v = 1 ⊗ₜ[k] v := by
    simp [evalCoact, hv]
  rw [actTwist_tmul, he, map_one, one_smul, constTwist, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]

end ClassicalLanglands

namespace HopfAlgebra

/-- In the adjoint representation of a commutative group every tangent vector is fixed. -/
theorem adjointCoact_of_isCocomm [HopfAlgebra k H] [Algebra.FiniteType k H] [IsCocomm k H]
    (ξ : PointDerivation k H) : adjointCoact k H ξ = ξ ⊗ₜ[k] (1 : H) := by
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  rw [evalTensor_adjointCoact, conjugatedForm_apply]
  have h : conjugationAlgHom k H = Algebra.TensorProduct.includeLeft := by
    have hc : Points.ofAlgHom k H Algebra.TensorProduct.includeRight *
        Points.ofAlgHom k H Algebra.TensorProduct.includeLeft =
          Points.ofAlgHom k H
              (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)) *
            Points.ofAlgHom k H Algebra.TensorProduct.includeRight :=
      Units.ext (by rw [Units.val_mul, Units.val_mul]; exact mul_comm _ _)
    unfold conjugationAlgHom
    rw [hc, mul_inv_cancel_right, Points.val_ofAlgHom]
  rw [h]
  simp [Algebra.algebraMap_eq_smul_one]

end HopfAlgebra
