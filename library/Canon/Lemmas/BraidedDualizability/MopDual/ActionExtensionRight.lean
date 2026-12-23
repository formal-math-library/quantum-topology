/-
Right actions extended along dense monoidal functors.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtension
import Canon.Lemmas.BraidedDualizability.MopDual.Mop
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Right actions extended along dense monoidal functors

* `BraidedDualizability.TensDual.exists_rightAction`: a functor of two variables that restricts
  to a right action along a dense monoidal functor is one, compatibly; this is
  `exists_leftAction` for the monoidal opposites.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite PrTensor
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {X : Type (u + 1)} [Category.{u} X]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {U : X ⥤ P}

attribute [local instance] TensorCat.mopPreadditiveStructure TensorCat.mopLinearStructure

variable [MonoidalCategory X] [MonoidalCategory P]

omit [MonoidalCategory X] [MonoidalCategory P] in
/-- A dense functor stays dense between the monoidal opposites. -/
theorem IsCocontDense.mopLift (hU : IsCocontDense k U) : IsCocontDense k U.mopLift := by
  intro L _ _ _ _ F G hF hG
  have hF' := (isCocontinuousLinear_mopFunctor (k := k) P).comp k hF
  have hG' := (isCocontinuousLinear_mopFunctor (k := k) P).comp k hG
  refine ⟨fun γ γ' h => ?_, fun τ => ?_⟩
  · ext p
    exact congrArg (fun t => t.app p.unmop) (hU.natTrans_ext hF' hG'
      (γ := Functor.whiskerLeft (mopFunctor P) γ) (γ' := Functor.whiskerLeft (mopFunctor P) γ')
      fun x => congrArg (fun t => t.app (MonoidalOpposite.mop x)) h)
  · obtain ⟨γ, hγ⟩ := hU.exists_natTrans hF' hG' (fun x => τ.app (MonoidalOpposite.mop x))
      (fun f => τ.naturality f.mop)
    exact ⟨{ app := fun p => γ.app p.unmop, naturality := fun _ _ f => γ.naturality f.unmop },
      NatTrans.ext (funext fun x => hγ x.unmop)⟩

omit [MonoidalCategory X] in
/-- The tensor product of the monoidal opposite is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_curriedTensor_mop
    (hP : IsCocontinuousBilinear k (curriedTensor P)) :
    IsCocontinuousBilinear k (curriedTensor Pᴹᵒᵖ) := by
  have h₁ := isCocontinuousLinear_mopFunctor (k := k) P
  have h₂ := isCocontinuousLinear_unmopFunctor (k := k) P
  exact ⟨fun p => (h₂.comp k ((hP.2 p.unmop).comp k h₁)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    fun p => (h₂.comp k ((hP.1 p.unmop).comp k h₁)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [IsLocallyPresentable.{u} M] [MonoidalRightAction X M] [U.Monoidal]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- A functor of two variables that restricts to a right action along a dense monoidal functor
is a right action, compatibly with the restriction. -/
theorem exists_rightAction (hU : IsCocontDense k U)
    (hP : IsCocontinuousBilinear k (curriedTensor P))
    (T : P ⥤ M ⥤ M) (hT : IsCocontinuousBilinear k T)
    (e : U ⋙ T ≅ MonoidalRightAction.curriedAction X M) :
    ∃ _ : MonoidalRightAction P M,
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction P M) ∧
        Nonempty (TensorCat.RightLinearOver U (𝟭 M)) := by
  let T' : Pᴹᵒᵖ ⥤ M ⥤ M := unmopFunctor P ⋙ T
  have hT' : IsCocontinuousBilinear k T' :=
    ⟨fun p => hT.1 p.unmop, fun m => (isCocontinuousLinear_unmopFunctor (k := k) P).comp k
      (hT.2 m)⟩
  let e' : U.mopLift ⋙ T' ≅ MonoidalLeftAction.curriedAction Xᴹᵒᵖ M :=
    NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun m => (e.app x.unmop).app m)
        fun g => (e.hom.app x.unmop).naturality g)
      fun f => NatTrans.ext (funext fun m =>
        congrArg (fun t => t.app m) (e.hom.naturality f.unmop))
  obtain ⟨A, hA, ⟨θ⟩⟩ := exists_leftAction hU.mopLift
    (isCocontinuousBilinear_curriedTensor_mop hP) T' hT' e'
  let R : MonoidalRightAction P M :=
    @MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction P M _ _ _ A
  refine ⟨R, ⟨fun p => (hA.1 (MonoidalOpposite.mop p)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    fun m => ((isCocontinuousLinear_mopFunctor (k := k) P).comp k (hA.2 m)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩, ⟨?_⟩⟩
  exact
    { iso := fun m x => θ.iso (MonoidalOpposite.mop x) m
      naturality_left := fun g x => θ.naturality_right (MonoidalOpposite.mop x) g
      naturality_right := fun m _ _ f => θ.naturality_left f.mop m
      associativity := fun m x y => θ.associativity (MonoidalOpposite.mop y) (MonoidalOpposite.mop x) m
      unitality := fun m => θ.unitality m }

end BraidedDualizability.TensDual
