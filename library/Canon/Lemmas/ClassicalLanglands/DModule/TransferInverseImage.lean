import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.FurtherNotions.TransferBimodule

/-!
# The transfer bimodule as an inverse image

For smooth `Y` in characteristic zero `D_{X→Y}` is the inverse image of the `O_Y`-module `D_Y`. The
pullback of an operator `P` corresponds to the operator `P` followed by the pullback of functions.

## Main results

* `ClassicalLanglands.pullbackSheafTensorIso_hom_one`: the inverse image of a module is its tensor
  product with the functions, where `1 ⊗ m` is the pullback of `m`.
* `ClassicalLanglands.exists_iso_pullback_operators`: the inverse image of `D_Y` is `D_{X→Y}`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry FurtherNotions
open AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction pullbackSectionHom)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- The inverse image of a module is its tensor product with the functions, and the pullback of a
section `m` is `1 ⊗ m`. -/
theorem pullbackSheafTensorIso_hom_one {k : Type u} [CommRing k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (M : Y.left.Modules) (V : Y.left.Opens)
    (m : Γ(M, V)) :
    ((pullbackSheafTensorIso f).hom.app M).val.app (op (f.left ⁻¹ᵁ V))
        ((structureBimodule f).tensorSection M (f.left ⁻¹ᵁ V)
          ((structureBimodule f).tmul (M := M.val) ⟨V, le_refl (f.left ⁻¹ᵁ V)⟩
            (1 : Γ(X.left, f.left ⁻¹ᵁ V)) m)) =
      ((pullbackPushforwardAdjunction f.left).unit.app M).app V m := by
  let T := structureBimodule f
  let adj : T.sheafTensorOnSheaves ⊣ Scheme.Modules.pushforward f.left :=
    T.sheafTensorAdjunction.ofNatIsoRight (sheafHomPushforwardIso f)
  have h : (adj.unit.app M).val.app (op V) m = T.tensorSection M (f.left ⁻¹ᵁ V)
      (T.tmul (M := M.val) ⟨V, le_refl (f.left ⁻¹ᵁ V)⟩ (1 : Γ(X.left, f.left ⁻¹ᵁ V)) m) := rfl
  have hf : pullbackSheafTensorIso f =
    adj.leftAdjointUniq (pullbackPushforwardAdjunction f.left) := rfl
  have e := adj.unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction f.left) M
  rw [← hf] at e
  refine (congrArg (((pullbackSheafTensorIso f).hom.app M).val.app (op (f.left ⁻¹ᵁ V)))
    h.symm).trans ?_
  exact congrArg (fun φ : M ⟶ (Scheme.Modules.pushforward f.left).obj
    ((Scheme.Modules.pullback f.left).obj M) => φ.val.app (op V) m) e

/-- **For smooth `Y` the transfer bimodule is the inverse image of the operators on `Y`**, as a
module over the functions of `X`. The pullback of an operator `P` is `P` followed by the pullback of
functions. -/
theorem exists_iso_pullback_operators {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (f : X ⟶ Y) :
    ∃ e : (Scheme.Modules.pullback f.left).obj (operatorModule Y) ≅ transferSheaf f,
      ∀ {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
        (P : differentialOperatorsOn Y V),
        e.hom.val.app (op U) (pullbackSectionHom f.left (operatorModule Y) h P) =
          transferPrecompose f h P (pullbackOperator f U) := by
  let M := operatorModule Y
  let T := structureBimodule f
  have := isIso_pullbackToTransfer f
  let i := (pullbackSheafTensorIso f).app M
  refine ⟨i.symm ≪≫ @asIso _ _ _ _ (pullbackToTransfer f) this, fun {U V} h P => ?_⟩
  let W := f.left ⁻¹ᵁ V
  let t : (T.sheafTensorOnSheaves.obj M).val.obj (op W) :=
    T.tensorSection M W (T.tmul (M := M.val) ⟨V, le_rfl⟩ (1 : Γ(X.left, W)) P)
  have ht : ((pullbackPushforwardAdjunction f.left).unit.app M).app V P =
      i.hom.val.app (op W) t := (pullbackSheafTensorIso_hom_one f M V P).symm
  have hi : i.inv.val.app (op W) (i.hom.val.app (op W) t) = t :=
    congrArg (fun φ : T.sheafTensorOnSheaves.obj M ⟶ T.sheafTensorOnSheaves.obj M =>
      φ.val.app (op W) t) i.hom_inv_id
  have hP : (pullbackToTransfer f).val.app (op W) (i.inv.val.app (op W)
      (((pullbackPushforwardAdjunction f.left).unit.app M).app V P)) =
        transferPrecompose f le_rfl P (pullbackOperator f W) := by
    refine (congrArg (fun z => (pullbackToTransfer f).val.app (op W)
      (i.inv.val.app (op W) z)) ht).trans ?_
    refine (congrArg ((pullbackToTransfer f).val.app (op W)) hi).trans ?_
    refine (pullbackToTransfer_extendTmul f ⟨V, le_rfl⟩ 1 P).trans ?_
    refine (congrArg (fun Q => transferLeftAction f _ Q (transferPrecompose f le_rfl P
      (pullbackOperator f W))) (map_one (mulOn X W))).trans ?_
    exact DFunLike.congr_fun (map_one (transferLeftAction f W)) _
  refine (PresheafOfModules.naturality_apply (i.inv ≫ pullbackToTransfer f).val (homOfLE h).op
    (((pullbackPushforwardAdjunction f.left).unit.app M).app V P)).trans ?_
  exact congrArg ((transferSheaf f).val.map (homOfLE h).op) hP

end ClassicalLanglands

end
