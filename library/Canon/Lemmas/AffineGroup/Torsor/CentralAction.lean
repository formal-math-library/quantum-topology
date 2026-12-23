/-
The automorphisms of an affine torsor by central points.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom

/-!
# Central points and affine torsors

A central point of the group with values in the base acts on an affine torsor by an automorphism.

## Main definition

* `HopfAlgebra.AffineTorsor.centralAut`: the automorphism.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {z : H →ₐ[k] B}

/-- The automorphism of a torsor by a central point. -/
def centralAut (P : AffineTorsor k H B) (hz : ∀ a, z.toLinearMap.rTensor H (comul (R := k) a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a))) : Hom (AlgHom.id k B) P P where
  toAlgHom := P.isAlgebraCoaction.act (AlgHom.id k P.A)
    (toConv ((IsScalarTower.toAlgHom k B P.A).comp z))
  isEquivariant := by
    let g := toConv ((IsScalarTower.toAlgHom k B P.A).comp z)
    let l : P.A →ₐ[k] P.A ⊗[k] H := Algebra.TensorProduct.includeLeft
    let r : WithConv (H →ₐ[k] P.A ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
    let g' : WithConv (H →ₐ[k] P.A ⊗[k] H) := toConv (l.comp g.ofConv)
    have h1 : g' * r = r * g' := by
      refine congrArg toConv (AlgHom.ext fun a ↦ ?_)
      have h3 (u : H ⊗[k] H) : Algebra.TensorProduct.lift g'.ofConv r.ofConv
          (fun _ _ ↦ Commute.all _ _) u = (IsScalarTower.toAlgHom k B P.A).toLinearMap.rTensor H
            (z.toLinearMap.rTensor H u) := by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a b => simp [g', r, g, l]
      have h4 (u : H ⊗[k] H) : Algebra.TensorProduct.lift r.ofConv g'.ofConv
          (fun _ _ ↦ Commute.all _ _) u = (IsScalarTower.toAlgHom k B P.A).toLinearMap.rTensor H
            (z.toLinearMap.rTensor H (TensorProduct.comm k H H u)) := by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a b => simp [g', r, g, l]
      exact (AlgHom.convMul_apply g' r a).trans ((h3 _).trans ((congrArg _ (hz a)).trans
        ((h4 _).symm.trans (AlgHom.convMul_apply r g' a).symm)))
    have h2 : (Algebra.TensorProduct.map (P.isAlgebraCoaction.act (AlgHom.id k P.A) g)
        (AlgHom.id k H)).comp P.isAlgebraCoaction.algHom =
          P.isAlgebraCoaction.algHom.comp (P.isAlgebraCoaction.act (AlgHom.id k P.A) g) := by
      have h3 : P.isAlgebraCoaction.algHom = P.isAlgebraCoaction.act l r :=
        P.isAlgebraCoaction.algHom_eq_act
      have h4 : (Algebra.TensorProduct.map (P.isAlgebraCoaction.act (AlgHom.id k P.A) g)
          (AlgHom.id k H)).comp l = P.isAlgebraCoaction.act l g' := by
        refine Eq.trans ?_ (P.isAlgebraCoaction.comp_act l (AlgHom.id k P.A) g)
        exact AlgHom.ext fun a ↦ by simp [l]
      have h5 : P.isAlgebraCoaction.algHom.comp g.ofConv = g'.ofConv :=
        AlgHom.ext fun a ↦ P.isTorsor.isInvariantOver (z a)
      have h6 : (Algebra.TensorProduct.map (P.isAlgebraCoaction.act (AlgHom.id k P.A) g)
          (AlgHom.id k H)).comp r.ofConv = r.ofConv := AlgHom.ext fun a ↦ by simp [r]
      rw [P.isAlgebraCoaction.comp_act, h5, AlgHom.comp_id]
      conv_lhs => rw [h3]
      conv_rhs => rw [h3]
      rw [P.isAlgebraCoaction.comp_act, h4, h6, toConv_ofConv, toConv_ofConv,
        P.isAlgebraCoaction.act_act, P.isAlgebraCoaction.act_act, h1]
    exact LinearMap.ext fun a ↦ DFunLike.congr_fun h2 a
  map_algebraMap b := P.isAlgebraCoaction.act_apply_of_mem_invariants _ _
    (RightComodule.mem_invariants.2 (P.isTorsor.isInvariantOver b))

variable (P : AffineTorsor k H B) (hz : ∀ a, z.toLinearMap.rTensor H (comul (R := k) a) =
  z.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a)))

/-- The automorphism multiplies semi-invariant functions by the value of the character. -/
theorem centralAut_apply {χ : H} {a : P.A} (ha : P.coaction.coact a = a ⊗ₜ χ) :
    (P.centralAut hz).toAlgHom a = algebraMap B P.A (z χ) * a := by
  refine (P.isAlgebraCoaction.act_apply _ _ a).trans ?_
  rw [ha, Algebra.TensorProduct.lift_tmul, mul_comm]
  rfl

/-- Maps of torsors commute with the automorphisms by one central point. -/
theorem Hom.apply_centralAut {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom ψ P P') {z' : H →ₐ[k] B'} (hzz' : ∀ a, ψ (z a) = z' a)
    (hz' : ∀ a, z'.toLinearMap.rTensor H (comul (R := k) a) =
      z'.toLinearMap.rTensor H (TensorProduct.comm k H H (comul a))) (a : P.A) :
    f.toAlgHom ((P.centralAut hz).toAlgHom a) = (P'.centralAut hz').toAlgHom (f.toAlgHom a) := by
  have h1 := P.isAlgebraCoaction.comp_act f.toAlgHom (AlgHom.id k P.A)
    (toConv ((IsScalarTower.toAlgHom k B P.A).comp z))
  have h2 := P.isAlgebraCoaction.act_comp_of_isEquivariant P'.isAlgebraCoaction f.isEquivariant
    (AlgHom.id k P'.A) (toConv ((IsScalarTower.toAlgHom k B' P'.A).comp z'))
  have h3 : f.toAlgHom.comp ((IsScalarTower.toAlgHom k B P.A).comp z) =
      (IsScalarTower.toAlgHom k B' P'.A).comp z' :=
    AlgHom.ext fun a ↦ (f.map_algebraMap _).trans (congrArg _ (hzz' a))
  refine DFunLike.congr_fun (h1.trans (Eq.trans ?_ h2.symm)) a
  rw [toConv_ofConv, h3]
  rfl

/-- The automorphism commutes with equivariant derivations that vanish on the values of the central
point. -/
theorem apply_centralAut {δ : Derivation k P.A P.A}
    (hδ : P.coaction.IsEquivariant P.coaction δ.toLinearMap)
    (hδz : ∀ a, δ (algebraMap B P.A (z a)) = 0) (a : P.A) :
    δ ((P.centralAut hz).toAlgHom a) = (P.centralAut hz).toAlgHom (δ a) := by
  have h1 : P.coaction.coact (δ a) = δ.toLinearMap.rTensor H (P.coaction.coact a) :=
    (hδ.apply a).symm
  refine (congrArg δ (P.isAlgebraCoaction.act_apply _ _ a)).trans
    (Eq.trans ?_ (P.isAlgebraCoaction.act_apply _ _ (δ a)).symm)
  rw [h1]
  induction P.coaction.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x h =>
    have h2 : δ (x * algebraMap B P.A (z h)) = δ x * algebraMap B P.A (z h) := by
      rw [δ.leibniz, hδz, smul_zero, zero_add, smul_eq_mul, mul_comm]
    simpa using h2

end HopfAlgebra.AffineTorsor
