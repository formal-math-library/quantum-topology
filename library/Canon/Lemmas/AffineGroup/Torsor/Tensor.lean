/-
Tensor products of comodule algebras over a fixed base.
-/
import Canon.Lemmas.AffineGroup.Torsor.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Fibred products of actions

For comodule algebras `A` and `E` fixing a ring `R`, the tensor product `A ⊗[R] E` is a comodule
algebra fixing `R` by the diagonal coaction; this is the product of `Spec A` and `Spec E` over
`Spec R`.

* `RightComodule.IsAlgebraCoaction.relTensor`: the diagonal comodule algebra.
* `RightComodule.IsAlgebraCoaction.isEquivariant_relIncludeLeft`,
  `RightComodule.IsAlgebraCoaction.isEquivariant_relIncludeRight`: the projections are
  equivariant.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule.IsAlgebraCoaction

variable {k H R A E : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  {P : RightComodule k H A} {Q : RightComodule k H E}

/-- The diagonal coaction on a tensor product over a fixed ring, as an algebra map. -/
def relTensorAlgHom (hP : P.IsAlgebraCoaction) (hPR : P.IsInvariantOver R)
    (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R) :
    A ⊗[R] E →ₐ[R] (A ⊗[R] E) ⊗[k] H :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.map (R := k) (S := R) Algebra.TensorProduct.includeLeft
      (AlgHom.id k H)).comp (hP.relAlgHom hPR))
    ((Algebra.TensorProduct.map (R := k) (S := R) Algebra.TensorProduct.includeRight
      (AlgHom.id k H)).comp (hQ.relAlgHom hQR))
    fun _ _ ↦ Commute.all _ _

variable (hP : P.IsAlgebraCoaction) (hPR : P.IsInvariantOver R) (hQ : Q.IsAlgebraCoaction)
  (hQR : Q.IsInvariantOver R)

/-- The first inclusion intertwines a coaction with the diagonal one. -/
theorem relTensorAlgHom_tmul_one (a : A) :
    hP.relTensorAlgHom hPR hQ hQR (a ⊗ₜ 1) =
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).restrictScalars k).toLinearMap.rTensor
        H (P.coact a) := by
  rw [relTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply,
    relAlgHom_apply]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The second inclusion intertwines a coaction with the diagonal one. -/
theorem relTensorAlgHom_one_tmul (e : E) :
    hP.relTensorAlgHom hPR hQ hQR (1 ⊗ₜ e) =
      ((Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E).restrictScalars
        k).toLinearMap.rTensor H (Q.coact e) := by
  rw [relTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
    relAlgHom_apply]
  induction Q.coact e using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

omit [Algebra k E] [IsScalarTower k R E] hP hPR hQ hQR in
/-- Algebra maps out of `A ⊗[R] E` that agree on both factors agree. -/
theorem algHom_relTensor_ext {T : Type*} [CommRing T] [Algebra k T] {f g : A ⊗[R] E →ₐ[k] T}
    (ha : ∀ a, f (a ⊗ₜ 1) = g (a ⊗ₜ 1)) (he : ∀ e, f (1 ⊗ₜ e) = g (1 ⊗ₜ e)) : f = g := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul a e =>
    rw [show (a ⊗ₜ e : A ⊗[R] E) = (a ⊗ₜ 1) * (1 ⊗ₜ e) by simp, map_mul, map_mul, ha, he]

/-- The diagonal comodule algebra on a tensor product over a fixed ring. -/
def relTensor : RightComodule k H (A ⊗[R] E) :=
  ofAlgHom ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k)
    (by
      have key : ((Algebra.TensorProduct.assoc k k k (A ⊗[R] E) H H).toAlgHom.comp
          (Algebra.TensorProduct.map ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k)
            (AlgHom.id k H))).comp ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k) =
          (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[R] E))
            (Bialgebra.comulAlgHom k H)).comp
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k) :=
        algHom_relTensor_ext
          (fun a ↦ (laws_apply_of_intertwine P _
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k).toLinearMap
            (LinearMap.ext fun x ↦ (hP.relTensorAlgHom_tmul_one hPR hQ hQR x).symm) a).1)
          (fun e ↦ (laws_apply_of_intertwine Q _
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k).toLinearMap
            (LinearMap.ext fun x ↦ (hP.relTensorAlgHom_one_tmul hPR hQ hQR x).symm) e).1)
      exact LinearMap.ext fun z ↦ DFunLike.congr_fun key z)
    (by
      have key : ((Algebra.TensorProduct.rid k k (A ⊗[R] E)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[R] E))
            (Bialgebra.counitAlgHom k H))).comp
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k) = AlgHom.id k _ :=
        algHom_relTensor_ext
          (fun a ↦ (laws_apply_of_intertwine P _
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k).toLinearMap
            (LinearMap.ext fun x ↦ (hP.relTensorAlgHom_tmul_one hPR hQ hQR x).symm) a).2)
          (fun e ↦ (laws_apply_of_intertwine Q _
            ((hP.relTensorAlgHom hPR hQ hQR).restrictScalars k).toLinearMap
            (LinearMap.ext fun x ↦ (hP.relTensorAlgHom_one_tmul hPR hQ hQR x).symm) e).2)
      exact LinearMap.ext fun z ↦ DFunLike.congr_fun key z)

/-- The diagonal coaction is an algebra map. -/
theorem isAlgebraCoaction_relTensor : (hP.relTensor hPR hQ hQR).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The diagonal coaction fixes the base. -/
theorem isInvariantOver_relTensor : (hP.relTensor hPR hQ hQR).IsInvariantOver R :=
  fun r ↦ (hP.relTensorAlgHom hPR hQ hQR).commutes r

/-- The first inclusion is equivariant. -/
theorem isEquivariant_relIncludeLeft :
    P.IsEquivariant (hP.relTensor hPR hQ hQR)
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] E).restrictScalars k).toLinearMap :=
  LinearMap.ext fun a ↦ (hP.relTensorAlgHom_tmul_one hPR hQ hQR a).symm

/-- The second inclusion is equivariant. -/
theorem isEquivariant_relIncludeRight :
    Q.IsEquivariant (hP.relTensor hPR hQ hQR)
      ((Algebra.TensorProduct.includeRight : E →ₐ[R] A ⊗[R] E).restrictScalars k).toLinearMap :=
  LinearMap.ext fun e ↦ (hP.relTensorAlgHom_one_tmul hPR hQ hQR e).symm

end RightComodule.IsAlgebraCoaction
