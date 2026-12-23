import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction

/-!
# Translation by a closed subgroup

A surjection `π` of Hopf algebras from `H'` to `H` makes `Spec H` a closed subgroup of `Spec H'`. It
acts on the functions of the group by right translation.

## Main definition

* `DerivedGeometry.subgroupCoaction`: right translation by the subgroup.

## Main results

* `DerivedGeometry.surjective_shear_subgroupCoaction`: the action is free.
* `DerivedGeometry.act_subgroupCoaction_toConv`: on points it is multiplication.
-/

universe u

open TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H)

/-- Right translation of functions on a group by a closed subgroup, as a map of algebras. -/
def subgroupTranslate : H' →ₐ[k] H' ⊗[k] H :=
  (Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)).comp (Bialgebra.comulAlgHom k H')

/-- Right translation of functions on a group by a closed subgroup. -/
def subgroupCoaction : RightComodule k H H' :=
  RightComodule.ofAlgHom (subgroupTranslate π)
    (LinearMap.ext fun a => by
      let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
      have h₁ : ∀ z : H' ⊗[k] H', TensorProduct.assoc k H' H H
          ((subgroupTranslate π).toLinearMap.rTensor H (p.lTensor H' z)) =
          TensorProduct.map LinearMap.id (TensorProduct.map p p)
            (TensorProduct.assoc k H' H' H'
              ((comul (R := k) (A := H')).rTensor H' z)) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, subgroupTranslate,
            AlgHom.toLinearMap_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
          induction comul (R := k) x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
          | tmul x₁ x₂ => simp [p]
      have h₂ : ∀ z : H' ⊗[k] H', TensorProduct.map LinearMap.id (TensorProduct.map p p)
          ((comul (R := k) (A := H')).lTensor H' z) =
            (comul (R := k) (A := H)).lTensor H' (p.lTensor H' z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
          exact congrArg (x ⊗ₜ[k] ·) (CoalgHomClass.map_comp_comul_apply π y)
      have hρ : ∀ b : H', (subgroupTranslate π).toLinearMap b = p.lTensor H' (comul b) :=
        fun b => rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hρ a, h₁, ← h₂]
      exact congrArg _ (DFunLike.congr_fun (RightComodule.self k H').coassoc a))
    (LinearMap.ext fun a => by
      let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
      have h : ∀ z : H' ⊗[k] H', (counit (R := k) (A := H)).lTensor H' (p.lTensor H' z) =
          (counit (R := k) (A := H')).lTensor H' z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => exact congrArg (x ⊗ₜ[k] ·) (CoalgHomClass.counit_comp_apply π y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact (congrArg _ (h (comul a))).trans
        (DFunLike.congr_fun (RightComodule.self k H').coact_counit a))

/-- Right translation is by algebra maps. -/
theorem isAlgebraCoaction_subgroupCoaction : (subgroupCoaction π).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- Right translation by a closed subgroup is free. -/
theorem surjective_shear_subgroupCoaction (hπ : Function.Surjective π) :
    Function.Surjective (isAlgebraCoaction_subgroupCoaction π).shear := by
  intro w
  let p : H' →ₗ[k] H := (π : H' →ₐ[k] H).toLinearMap
  obtain ⟨w', rfl⟩ := LinearMap.lTensor_surjective H' (g := p) hπ w
  obtain ⟨z, rfl⟩ := (HopfAlgebra.isTorsor_regular k H').bijective_relShear.2 w'
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by simp only [map_add, hx', hy']⟩
  | tmul a b =>
    refine ⟨a ⊗ₜ b, ?_⟩
    rw [IsAlgebraCoaction.shear_tmul, relShear_tmul]
    change (a ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)
      (comul b) = Algebra.TensorProduct.map (AlgHom.id k H') (π : H' →ₐ[k] H)
        ((a ⊗ₜ[k] (1 : H')) * comul b)
    rw [map_mul, Algebra.TensorProduct.map_tmul, map_one]
    rfl

/-- The subgroup acts on the points of the group by multiplication. -/
theorem act_subgroupCoaction_toConv {T : Type*} [CommRing T] [Algebra k T] (x : H' →ₐ[k] T)
    (s : H →ₐ[k] T) : (isAlgebraCoaction_subgroupCoaction π).act x (toConv s) =
      (toConv x * toConv (s.comp (π : H' →ₐ[k] H))).ofConv := by
  refine AlgHom.ext fun a => ?_
  rw [act_apply, AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift x _ _ (Algebra.TensorProduct.map (AlgHom.id k H')
    (π : H' →ₐ[k] H) (comul a)) = _
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

end DerivedGeometry
