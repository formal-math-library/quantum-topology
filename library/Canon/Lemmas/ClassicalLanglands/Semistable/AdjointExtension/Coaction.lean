/-
The adjoint representation after an extension of the field.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie

/-!
# The adjoint coaction after an extension of the field

Let `G = Spec H` be an affine algebraic group over a field `k` and `K` a field over `k`.  The
adjoint coaction of `G_K` on a point derivation of `H` is the one of `G`.

## Main definitions

* `FieldExtension.extendFunction`, `FieldExtension.extendLie`: functions on `G` and tangent vectors
  of `G` over the field `K`.

## Main results

* `FieldExtension.conjugationAlgHom_tmul`: conjugation is the same over both fields.
* `FieldExtension.adjointCoact_extend`: the adjoint coaction is the same over both fields.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct WithConv

namespace FieldExtension

section Points

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {K : Type*} [Field K]
  [Algebra k K] {R : Type*} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

/-- The restriction of points over `K` to the functions over `k` is multiplicative. -/
def restrictPoint : WithConv (K ⊗[k] H →ₐ[K] R) →* WithConv (H →ₐ[k] R) where
  toFun f := toConv ((f.ofConv.restrictScalars k).comp Algebra.TensorProduct.includeRight)
  map_one' := WithConv.ofConv_injective (AlgHom.ext fun a => by
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply])
  map_mul' f g := WithConv.ofConv_injective (AlgHom.ext fun a => by
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeRight_apply, AlgHom.convMul_apply, comul_tmul]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, hx, hy]
    | tmul x y => simp [CommSemiring.comul_apply])

end Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] (K : Type u) [Field K]
  [Algebra k K]

/-- The functions on `G × G` as functions after an extension of the field. -/
def extendPair : H ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[K] (K ⊗[k] H) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft :
      K ⊗[k] H →ₐ[K] (K ⊗[k] H) ⊗[K] (K ⊗[k] H)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
    (((Algebra.TensorProduct.includeRight :
      K ⊗[k] H →ₐ[K] (K ⊗[k] H) ⊗[K] (K ⊗[k] H)).restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
    fun _ _ => Commute.all _ _

/-- Its values. -/
@[simp]
theorem extendPair_tmul (a b : H) :
    extendPair K (a ⊗ₜ[k] b) = (1 ⊗ₜ[k] a) ⊗ₜ[K] (1 ⊗ₜ[k] b) := by
  simp [extendPair]

/-- Conjugation is the same over both fields. -/
theorem conjugationAlgHom_tmul (a : H) :
    conjugationAlgHom K (K ⊗[k] H) (1 ⊗ₜ a) = extendPair K (conjugationAlgHom k H a) := by
  let R := (K ⊗[k] H) ⊗[K] (K ⊗[k] H)
  let r : Points K (K ⊗[k] H) R →* Points k H R := Units.map restrictPoint
  have h : ∀ f : K ⊗[k] H →ₐ[K] R, r (Points.ofAlgHom K (K ⊗[k] H) f) =
      Points.ofAlgHom k H ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight) :=
    fun f => Points.val_injective (by
      rw [Points.val_ofAlgHom, Units.coe_map, Points.val_ofAlgHom]
      rfl)
  have h1 := congrArg r (comp_conjugationAlgHom (AlgHom.id K R))
  have h2 := comp_conjugationAlgHom (extendPair (k := k) (H := H) K)
  have e1 : ((extendPair (k := k) (H := H) K).comp Algebra.TensorProduct.includeLeft) =
      (((AlgHom.id K R).comp Algebra.TensorProduct.includeLeft).restrictScalars k).comp
        Algebra.TensorProduct.includeRight := AlgHom.ext fun a => by
    simp [R, Algebra.TensorProduct.one_def]
  have e2 : ((extendPair (k := k) (H := H) K).comp Algebra.TensorProduct.includeRight) =
      (((AlgHom.id K R).comp Algebra.TensorProduct.includeRight).restrictScalars k).comp
        Algebra.TensorProduct.includeRight := AlgHom.ext fun a => by
    simp [R, Algebra.TensorProduct.one_def]
  rw [map_mul, map_mul, map_inv, h, h, h, ← e1, ← e2, ← h2] at h1
  have h3 := congrArg (fun g : Points k H _ => g.val.ofConv a) h1
  rwa [Points.val_ofAlgHom, Points.val_ofAlgHom] at h3

/-- Functions on `G` as functions after an extension of the field, as a semilinear map. -/
def extendFunction : H →ₛₗ[algebraMap k K] K ⊗[k] H where
  toFun a := 1 ⊗ₜ a
  map_add' := tmul_add 1
  map_smul' c a := by rw [← smul_tmul, smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

/-- Its values. -/
@[simp]
theorem extendFunction_apply (a : H) : extendFunction K a = (1 : K) ⊗ₜ[k] a :=
  rfl

/-- Point derivations after an extension of the field, as a semilinear map. -/
def extendLie : PointDerivation k H →ₛₗ[algebraMap k K] PointDerivation K (K ⊗[k] H) where
  toFun := CurveTorsor.extend K
  map_add' := CurveTorsor.extend_add K
  map_smul' := CurveTorsor.extend_smul K

/-- Its values. -/
@[simp]
theorem extendLie_apply (ξ : PointDerivation k H) : extendLie K ξ = CurveTorsor.extend K ξ :=
  rfl

/-- **The adjoint coaction is the same over both fields.** -/
theorem adjointCoact_extend [Algebra.FiniteType k H] (ξ : PointDerivation k H) :
    adjointCoact K (K ⊗[k] H) (CurveTorsor.extend K ξ) =
      TensorProduct.map (extendLie K) (extendFunction K) (adjointCoact k H ξ) := by
  refine evalTensor_injective (TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun a => ?_)))
  have h1 : ∀ z : PointDerivation k H ⊗[k] H,
      evalTensor K (K ⊗[k] H) _ (TensorProduct.map (extendLie K) (extendFunction K) z) (1 ⊗ₜ a) =
        extendFunction K (evalTensor k H H z a) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η b => simp
  have h2 : ∀ z : H ⊗[k] H, TensorProduct.lid K (K ⊗[k] H)
      ((PointDerivation.toForm K _ (CurveTorsor.extend K ξ)).rTensor _ (extendPair K z)) =
        extendFunction K (TensorProduct.lid k H
          ((PointDerivation.toForm k H ξ).rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  change evalTensor K (K ⊗[k] H) _ _ (1 ⊗ₜ a) = evalTensor K (K ⊗[k] H) _ _ (1 ⊗ₜ a)
  rw [h1, evalTensor_adjointCoact, evalTensor_adjointCoact, conjugatedForm_apply,
    conjugatedForm_apply, conjugationAlgHom_tmul, h2]

end FieldExtension

end
