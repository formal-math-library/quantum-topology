/-
Representations of an affine group scheme through the operators of its points.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandraModules.Family
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The operators of a representation

A representation of an affine group scheme `Spec A` on a module `V` is a family of operators on
`R ⊗ V`, one for each `R`-point, compatible with base change and with products.  All of them come
from one operator on `A ⊗ V`.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `extendCoact`: the operator on `A ⊗ V` of a linear map `V → V ⊗ A`.
* `pointHom`: the operators of the `R`-points.
* `IsMultiplicative`: the operators on `A ⊗ V` whose base changes are multiplicative.
* `comoduleOfOperator`: the representation of an invertible one.
-/

noncomputable section

open TensorProduct WithConv
open Algebra.TensorProduct (includeLeft includeRight)

universe u

namespace ComplementaryLemmas.HarishChandraModules

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A] {V : Type*}
  [AddCommGroup V] [Module k V] {R : Type u} [CommRing R] [Algebra k R]

/-- A linear map `V → V ⊗ A` as an operator on the functions on the group with values in `V`. -/
def extendCoact (c : V →ₗ[k] V ⊗[k] A) : A ⊗[k] V →ₗ[A] A ⊗[k] V :=
  ((TensorProduct.comm k V A).toLinearMap ∘ₗ c).liftBaseChange A

/-- The values of `extendCoact` on constant functions. -/
@[simp]
theorem extendCoact_one_tmul (c : V →ₗ[k] V ⊗[k] A) (v : V) :
    extendCoact c (1 ⊗ₜ v) = TensorProduct.comm k V A (c v) := by
  simp [extendCoact]

/-- The operators of two points, one after the other. -/
theorem push_push_extendCoact (c : V →ₗ[k] V ⊗[k] A) (p q : A →ₐ[k] R) (v : V) :
    push p (extendCoact c) (push q (extendCoact c) (1 ⊗ₜ v)) =
      (Algebra.TensorProduct.lift p q fun _ _ ↦ Commute.all _ _).toLinearMap.rTensor V
        (TensorProduct.comm k V (A ⊗[k] A) (TensorProduct.assoc k V A A (c.rTensor A (c v)))) := by
  rw [push_one_tmul, extendCoact_one_tmul]
  induction c v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w a =>
    have h : q a ⊗ₜ[k] w = q a • ((1 : R) ⊗ₜ[k] w) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, h, map_smul,
      push_one_tmul, extendCoact_one_tmul, LinearMap.rTensor_tmul]
    induction c w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, add_tmul, hx, hy]
    | tmul u b => simp [smul_tmul', mul_comm]

/-- The operator of a product of two points. -/
theorem push_mul_extendCoact (c : V →ₗ[k] V ⊗[k] A) (p q : WithConv (A →ₐ[k] R)) (v : V) :
    push (p * q).ofConv (extendCoact c) (1 ⊗ₜ v) =
      (Algebra.TensorProduct.lift p.ofConv q.ofConv
        fun _ _ ↦ Commute.all _ _).toLinearMap.rTensor V
          (TensorProduct.comm k V (A ⊗[k] A) (Coalgebra.comul.lTensor V (c v))) := by
  rw [push_one_tmul, extendCoact_one_tmul]
  induction c v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w a => exact congrArg (· ⊗ₜ[k] w) (AlgHom.convMul_apply p q a)

/-- The operator of the unit of the group. -/
theorem push_one_extendCoact (c : V →ₗ[k] V ⊗[k] A) (v : V) :
    push (1 : WithConv (A →ₐ[k] R)).ofConv (extendCoact c) (1 ⊗ₜ v) =
      (1 : R) ⊗ₜ[k] TensorProduct.rid k V (Coalgebra.counit.lTensor V (c v)) := by
  rw [push_one_tmul, extendCoact_one_tmul]
  induction c v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul w a =>
    rw [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, tmul_smul, smul_tmul', AlgHom.convOne_def]
    exact congrArg (· ⊗ₜ[k] w) (Algebra.algebraMap_eq_smul_one _)

/-- The operators of a representation at the `R`-points of the group. -/
def pointHom (c : RightComodule k A V) (R : Type u) [CommRing R] [Algebra k R] :
    WithConv (A →ₐ[k] R) →* Module.End R (R ⊗[k] V) where
  toFun p := push p.ofConv (extendCoact c.coact)
  map_one' := ext_one_tmul fun v ↦ (push_one_extendCoact c.coact v).trans
    (congrArg ((1 : R) ⊗ₜ[k] ·) (LinearMap.congr_fun c.coact_counit v))
  map_mul' p q := ext_one_tmul fun v ↦ (push_mul_extendCoact c.coact p q v).trans <|
    (congrArg _ (congrArg _ (LinearMap.congr_fun c.coassoc v).symm)).trans
      (push_push_extendCoact c.coact p.ofConv q.ofConv v).symm

/-- The linear map `V → V ⊗ A` of an operator on the functions on the group with values in `V`. -/
def coactOfOperator (W : Module.End A (A ⊗[k] V)) : V →ₗ[k] V ⊗[k] A :=
  (TensorProduct.comm k A V).toLinearMap ∘ₗ W.restrictScalars k ∘ₗ TensorProduct.mk k A V 1

/-- An operator is determined by its values on the constant functions. -/
@[simp]
theorem extendCoact_coactOfOperator (W : Module.End A (A ⊗[k] V)) :
    extendCoact (coactOfOperator W) = W :=
  ext_one_tmul fun v ↦ (extendCoact_one_tmul (coactOfOperator W) v).trans
    ((TensorProduct.comm k A V).symm_apply_apply (W (1 ⊗ₜ v)))

/-- An invertible operator is multiplicative on two points if and only if its inverse is so in the
other order. -/
theorem push_mul_iff_inv (W : (Module.End A (A ⊗[k] V))ˣ) (p q : WithConv (A →ₐ[k] R)) :
    push (p * q).ofConv W.val = push p.ofConv W.val ∘ₗ push q.ofConv W.val ↔
      push (p * q).ofConv W⁻¹.val = push q.ofConv W⁻¹.val ∘ₗ push p.ofConv W⁻¹.val := by
  let u (p : WithConv (A →ₐ[k] R)) := Units.map (MonoidHomClass.toMonoidHom (pushEnd p.ofConv V)) W
  have h : u (p * q) = u p * u q ↔ (u (p * q))⁻¹ = (u q)⁻¹ * (u p)⁻¹ := by
    rw [← mul_inv_rev, inv_inj]
  rwa [Units.ext_iff, Units.ext_iff] at h

/-- An operator on the functions on the group with values in `V` is multiplicative if its base
changes along the points of the group are so. -/
def IsMultiplicative (W : Module.End A (A ⊗[k] V)) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (p q : WithConv (A →ₐ[k] R)),
    push (p * q).ofConv W = push p.ofConv W ∘ₗ push q.ofConv W

/-- The operator of a representation is multiplicative. -/
theorem isMultiplicative_extendCoact (c : RightComodule k A V) :
    IsMultiplicative (extendCoact c.coact) :=
  fun R _ _ ↦ (pointHom c R).map_mul

/-- The operator of a representation is invertible. -/
theorem exists_units_eq_extendCoact (c : RightComodule k A V) :
    ∃ W : (Module.End A (A ⊗[k] V))ˣ, W.val = extendCoact c.coact :=
  ⟨(pointHom c A).toHomUnits (toConv (AlgHom.id k A)), push_algHom_id (extendCoact c.coact)⟩

section OfOperator

variable {W : (Module.End A (A ⊗[k] V))ˣ} (hW : IsMultiplicative W.val)

include hW in
/-- An invertible operator that is multiplicative is the identity at the unit of the group. -/
theorem IsMultiplicative.push_one :
    push (1 : WithConv (A →ₐ[k] R)).ofConv W.val = LinearMap.id := by
  have h₁ := hW R 1 1
  rw [one_mul] at h₁
  let u := Units.map (MonoidHomClass.toMonoidHom (pushEnd (1 : WithConv (A →ₐ[k] R)).ofConv V)) W
  have h₂ : u * u = u := Units.ext h₁.symm
  exact congrArg Units.val (mul_eq_left.1 h₂)

/-- The representation of an invertible operator that is multiplicative. -/
def comoduleOfOperator : RightComodule k A V where
  coact := coactOfOperator W.val
  coassoc := LinearMap.ext fun v ↦ (TensorProduct.comm k V (A ⊗[k] A)).injective <| by
    have h := LinearMap.congr_fun (hW (A ⊗[k] A) (toConv includeLeft) (toConv includeRight))
      (1 ⊗ₜ v)
    rw [← extendCoact_coactOfOperator W.val, push_mul_extendCoact, LinearMap.comp_apply,
      push_push_extendCoact, ofConv_toConv, ofConv_toConv,
      Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.toLinearMap_id,
      LinearMap.rTensor_id] at h
    exact h.symm
  coact_counit := LinearMap.ext fun v ↦ by
    have h := LinearMap.congr_fun (hW.push_one (R := k)) (1 ⊗ₜ v)
    rw [← extendCoact_coactOfOperator W.val, push_one_extendCoact] at h
    exact (TensorProduct.lid k V).symm.injective h

/-- The operator of the representation. -/
theorem extendCoact_comoduleOfOperator : extendCoact (comoduleOfOperator hW).coact = W.val :=
  extendCoact_coactOfOperator W.val

end OfOperator

end ComplementaryLemmas.HarishChandraModules
