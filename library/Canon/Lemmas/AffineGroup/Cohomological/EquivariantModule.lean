/-
Equivariant modules over a comodule algebra with a total integral are injective comodules.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.Comodule.Comonadic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Equivariant modules

An equivariant module over a comodule algebra `A` is a comodule with an action of `A` along
which the coaction is semilinear.  If `A` has a total integral `φ`, then
`m ⊗ h ↦ φ (S m₁ h) • m₀` is an equivariant retraction of the coaction, so every equivariant
module is an injective comodule.

## Main results

* `RightComodule.EquivariantModule.exists_retraction`: the retraction of the coaction.
* `RightComodule.EquivariantModule.injective`: injectivity.
-/

noncomputable section

open Coalgebra TensorProduct CategoryTheory WithConv

universe u

namespace RightComodule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

variable (H) in
/-- The action of `A ⊗ H` on `M ⊗ H` for an `A`-module `M`. -/
def tensorAct (M : Type u) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    A ⊗[k] H →ₗ[k] M ⊗[k] H →ₗ[k] M ⊗[k] H :=
  TensorProduct.map₂ ((Algebra.lsmul k k M).toLinearMap : A →ₗ[k] M →ₗ[k] M) (LinearMap.mul k H)

/-- The action on pure tensors. -/
@[simp]
theorem tensorAct_tmul {M : Type u} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (a : A) (h : H) (m : M) (g : H) :
    tensorAct H M (a ⊗ₜ[k] h) (m ⊗ₜ[k] g) = (a • m) ⊗ₜ[k] (h * g) := by
  simp [tensorAct]

/-- A comodule with an action of a comodule algebra along which the coaction is semilinear. -/
structure EquivariantModule (P : RightComodule k H A) where
  /-- The underlying comodule. -/
  comod : Comod.{u, u, u} k H
  /-- The action. -/
  [module : Module A comod.carrier]
  [tower : IsScalarTower k A comod.carrier]
  /-- The coaction is semilinear. -/
  coact_smul : ∀ (a : A) (m : comod.carrier),
    comod.coact (a • m) = tensorAct H comod.carrier (P.coact a) (comod.coact m)

/-- The action of an equivariant module. -/
instance EquivariantModule.instModule {P : RightComodule k H A} (M : EquivariantModule P) :
    Module A M.comod.carrier :=
  M.module

/-- The action of an equivariant module extends that of the field. -/
instance EquivariantModule.instIsScalarTower {P : RightComodule k H A}
    (M : EquivariantModule P) : IsScalarTower k A M.comod.carrier :=
  M.tower

namespace EquivariantModule

variable {P : RightComodule k H A}

/-- An equivariant module over a comodule algebra with a total integral has an equivariant
retraction of its coaction from the cofree comodule. -/
theorem exists_retraction (M : EquivariantModule P) {φ : H →ₗ[k] A} (hφ : P.IsTotalIntegral φ) :
    ∃ r : M.comod.carrier ⊗[k] H →ₗ[k] M.comod.carrier,
      r ∘ₗ M.comod.coact = LinearMap.id ∧ ∀ z, M.comod.coact (r z) =
        r.rTensor H ((TensorProduct.assoc k M.comod.carrier H H).symm
          ((comul (R := k) (A := H)).lTensor M.comod.carrier z)) := by
  classical
  let S := HopfAlgebra.antipode k (A := H)
  let X := M.comod.carrier
  let δ := M.comod.coact
  let u : X →ₗ[k] X ⊗[k] H := S.lTensor X ∘ₗ δ
  let act : X ⊗[k] H →ₗ[k] X := TensorProduct.lift (((Algebra.lsmul k k X).toLinearMap ∘ₗ φ).flip)
  let rm : X ⊗[k] H →ₗ[k] H →ₗ[k] X ⊗[k] H :=
    LinearMap.mk₂ k (fun w h ↦ (LinearMap.mulRight k h).lTensor X w)
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun w h h' ↦ by
        rw [show LinearMap.mulRight k (h + h') = LinearMap.mulRight k h + LinearMap.mulRight k h'
          from LinearMap.ext fun x ↦ mul_add x h h', LinearMap.lTensor_add, LinearMap.add_apply])
      (fun c w h ↦ by
        rw [show LinearMap.mulRight k (c • h) = c • LinearMap.mulRight k h
          from LinearMap.ext fun x ↦ mul_smul_comm c x h, LinearMap.lTensor_smul,
          LinearMap.smul_apply])
  let Ψ : X ⊗[k] H →ₗ[k] X ⊗[k] H := TensorProduct.lift (rm ∘ₗ u)
  let r : X ⊗[k] H →ₗ[k] X := act ∘ₗ Ψ
  -- the coaction on `X ⊗ H` of the diagonal action
  let D : X ⊗[k] H →ₗ[k] (X ⊗[k] H) ⊗[k] H :=
    TensorProduct.lift
      (((TensorProduct.map₂ (TensorProduct.mk k X H) (LinearMap.mul k H)) ∘ₗ δ).compl₂
        (comul (R := k) (A := H)))
  have hD : ∀ x g, D (x ⊗ₜ g) =
      TensorProduct.map₂ (TensorProduct.mk k X H) (LinearMap.mul k H) (δ x) (comul g) :=
    fun x g ↦ rfl
  -- `u m` is invariant for the diagonal action
  let Θ : H ⊗[k] H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.productMap
    Algebra.TensorProduct.includeRight
    ((Bialgebra.comulAlgHom k H).comp (HopfAlgebra.antipodeAlgHom k H))
  have hΘ : ∀ h : H, Θ (comul h) = S h ⊗ₜ 1 := by
    let i₁ : WithConv (H →ₐ[k] H ⊗[k] H) :=
      toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
    let i₂ : WithConv (H →ₐ[k] H ⊗[k] H) :=
      toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
    have hcom : toConv (Bialgebra.comulAlgHom k H) = i₁ * i₂ := by
      apply WithConv.ofConv_injective
      refine AlgHom.ext fun h ↦ ?_
      rw [AlgHom.convMul_def]
      change comul h = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
        Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight (comul h))
      induction comul (R := k) h using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
    have hkey : i₂ * (toConv (Bialgebra.comulAlgHom k H))⁻¹ = i₁⁻¹ := by
      rw [hcom]
      have h1 : i₁ * (i₂ * (i₁ * i₂)⁻¹) = 1 :=
        (mul_assoc _ _ _).symm.trans (mul_inv_cancel (i₁ * i₂))
      calc i₂ * (i₁ * i₂)⁻¹ = 1 * (i₂ * (i₁ * i₂)⁻¹) := (one_mul _).symm
        _ = i₁⁻¹ * i₁ * (i₂ * (i₁ * i₂)⁻¹) :=
          congrArg (· * (i₂ * (i₁ * i₂)⁻¹)) (inv_mul_cancel i₁).symm
        _ = i₁⁻¹ * 1 := (mul_assoc _ _ _).trans (congrArg (i₁⁻¹ * ·) h1)
        _ = i₁⁻¹ := mul_one _
    intro h
    have := AlgHom.congr_fun (congrArg WithConv.ofConv hkey) h
    rw [AlgHom.convMul_def] at this
    refine Eq.trans ?_ (this.trans rfl)
    change Θ (comul h) = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      Algebra.TensorProduct.includeRight _ (comul h))
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.lmul' k),
      ← Algebra.TensorProduct.productMap_eq_comp_map]
    rfl
  let Ξ : (X ⊗[k] H) ⊗[k] H →ₗ[k] (X ⊗[k] H) ⊗[k] H :=
    (TensorProduct.assoc k X H H).symm.toLinearMap ∘ₗ Θ.toLinearMap.lTensor X ∘ₗ
      (TensorProduct.assoc k X H H).toLinearMap
  have hΞ : ∀ (z : X ⊗[k] H) (g : H), Ξ (z ⊗ₜ g) =
      TensorProduct.map₂ (TensorProduct.mk k X H) (LinearMap.mul k H) z (comul (S g)) := by
    intro z g
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y c =>
      have h1 : Θ (c ⊗ₜ g) = (1 ⊗ₜ c) * comul (S g) := by
        simp [Θ, S]
      simp only [Ξ, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, h1]
      induction comul (R := k) (S g) using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [mul_add, tmul_add, map_add, ha, hb]
    | add z z' hz hz' => simp only [add_tmul, map_add, LinearMap.add_apply, hz, hz']
  have hDu : ∀ m, D (u m) = u m ⊗ₜ 1 := by
    intro m
    have h1 : ∀ w : X ⊗[k] H, D (S.lTensor X w) = Ξ (δ.rTensor H w) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x g => simp [hD, hΞ]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h2 : Ξ (δ.rTensor H (δ m)) = (TensorProduct.assoc k X H H).symm
        (Θ.toLinearMap.lTensor X ((comul (R := k) (A := H)).lTensor X (δ m))) := by
      simp only [Ξ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [M.comod.coassoc_apply m]
    rw [show u m = S.lTensor X (δ m) from rfl, h1, h2]
    induction δ m using TensorProduct.induction_on with
    | zero => simp
    | tmul x h => simp [hΘ]
    | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
  have hDmul : ∀ (w : X ⊗[k] H) (h : H), D ((LinearMap.mulRight k h).lTensor X w) =
      TensorProduct.map₂ rm (LinearMap.mul k H) (D w) (comul h) := by
    intro w h
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x g =>
      simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, hD, Bialgebra.comul_mul]
      induction comul (R := k) g using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | tmul a' b' =>
          induction δ x using TensorProduct.induction_on with
          | zero => simp
          | tmul y c => simp [rm, mul_assoc]
          | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
        | add h h' hh hh' => simp only [mul_add, map_add, hh, hh']
      | add a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have hact : ∀ w, δ (act w) = act.rTensor H (D w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x g =>
      rw [show act (x ⊗ₜ g) = φ g • x from rfl, M.coact_smul, hD,
        ← show φ.rTensor H (comul g) = P.coact (φ g) from hφ.1.apply g]
      induction comul (R := k) g using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction δ x using TensorProduct.induction_on with
        | zero => simp
        | tmul y c =>
          rw [LinearMap.rTensor_tmul, tensorAct_tmul, mul_comm b c]
          simp [act]
        | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨r, ?_, ?_⟩
  · refine LinearMap.ext fun m ↦ ?_
    have h1 : ∀ w : X ⊗[k] H, Ψ w = ((LinearMap.mul' k H ∘ₗ S.rTensor H).lTensor X)
        ((TensorProduct.assoc k X H H) (δ.rTensor H w)) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        simp only [Ψ, TensorProduct.lift.tmul, LinearMap.comp_apply, u, LinearMap.rTensor_tmul]
        induction δ x using TensorProduct.induction_on with
        | zero => simp
        | tmul y c => simp [rm]
        | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, add_tmul, hy, hy']
      | add a b ha hb => simp only [map_add, ha, hb]
    have h2 : Ψ (δ m) = m ⊗ₜ 1 := by
      rw [h1, M.comod.coassoc_apply m, ← LinearMap.lTensor_comp_apply,
        show (LinearMap.mul' k H ∘ₗ S.rTensor H) ∘ₗ comul (R := k) (A := H) =
          Algebra.linearMap k H ∘ₗ counit (R := k) (A := H) from
          HopfAlgebra.mul_antipode_rTensor_comul, LinearMap.lTensor_comp_apply,
        M.comod.counit_apply m]
      simp
    change act (Ψ (δ m)) = m
    rw [h2]
    change φ 1 • m = m
    rw [hφ.2, one_smul]
  · intro z
    have key : ∀ z, D (Ψ z) = Ψ.rTensor H ((TensorProduct.assoc k X H H).symm
        ((comul (R := k) (A := H)).lTensor X z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m h =>
        rw [show Ψ (m ⊗ₜ h) = (LinearMap.mulRight k h).lTensor X (u m) from rfl, hDmul, hDu,
          LinearMap.lTensor_tmul]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Ψ]
        | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
    change δ (act (Ψ z)) = (act ∘ₗ Ψ).rTensor H _
    rw [hact, key, LinearMap.rTensor_comp_apply]

/-- Equivariant modules over a comodule algebra with a total integral are injective
comodules. -/
theorem injective (M : EquivariantModule P) {φ : H →ₗ[k] A} (hφ : P.IsTotalIntegral φ) :
    Injective M.comod := by
  obtain ⟨r, hr, hrδ⟩ := M.exists_retraction hφ
  constructor
  intro X Y g f hf
  have hinj : Function.Injective (Comod.Hom.toLinearMap f) :=
    (ModuleCat.mono_iff_injective ((Comod.forget k H).map f)).mp inferInstance
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective (Comod.Hom.toLinearMap f)
    (LinearMap.ker_eq_bot.mpr hinj)
  let l : Y.carrier →ₗ[k] M.comod.carrier := Comod.Hom.toLinearMap g ∘ₗ s
  have hnat : ∀ (f : Y.carrier →ₗ[k] M.comod.carrier) (z : (Y.carrier ⊗[k] H) ⊗[k] H),
      (f.rTensor H).rTensor H z = (TensorProduct.assoc k M.comod.carrier H H).symm
        (f.rTensor (H ⊗[k] H) (TensorProduct.assoc k Y.carrier H H z)) := fun f z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w h =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul y c => simp
      | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨Comod.ofHom (r ∘ₗ l.rTensor H ∘ₗ Y.coact) (LinearMap.ext fun y ↦ ?_),
    Comod.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  · simp only [LinearMap.comp_apply, hrδ, LinearMap.rTensor_comp_apply]
    congr 1
    rw [hnat, Y.coassoc_apply y]
    congr 1
    induction Y.coact y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  · simp only [Comod.toLinearMap_comp, Comod.toLinearMap_ofHom, LinearMap.comp_apply,
      Comod.Hom.comm_apply, ← LinearMap.rTensor_comp_apply]
    rw [show l ∘ₗ Comod.Hom.toLinearMap f = Comod.Hom.toLinearMap g from by
      rw [LinearMap.comp_assoc, hs, LinearMap.comp_id], ← Comod.Hom.comm_apply g x]
    exact LinearMap.congr_fun hr _

end EquivariantModule

end RightComodule
