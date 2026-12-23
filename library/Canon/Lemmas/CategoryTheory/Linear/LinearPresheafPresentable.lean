/-
The category of linear presheaves on a small linear category is locally finitely presentable.
-/
import Canon.CategoryTheory.Linear.CompactProjective
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.YonedaTensor
import Canon.Lemmas.PrTensor.CompactProjective
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Linear presheaves form a locally finitely presentable category

Let `A` be a small `k`-linear category. The linear presheaves on `A` are closed under small
colimits of presheaves, so their category has small colimits, computed objectwise. By the Yoneda
lemma the morphisms out of a representable presheaf are the values at its object, so representable
presheaves are compact projective and form a strong generator. Hence the category of linear
presheaves is locally finitely presentable.

## Main results

* `CategoryTheory.Linear.isClosedUnderColimitsOfShape_isLinearPresheaf`
* `CategoryTheory.Linear.isCompactProjective_yonedaModule`
* `CategoryTheory.Linear.isStrongGenerator_ofObj_yonedaModule`
* `CategoryTheory.Linear.isLocallyFinitelyPresentable_leftModule`
-/

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory

namespace Linear

section Closed

variable (k : Type w) [CommRing k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
  (J : Type v) [SmallCategory J]

/-- A small colimit of linear presheaves, taken among all presheaves of modules, is linear. -/
instance isClosedUnderColimitsOfShape_isLinearPresheaf :
    (IsLinearPresheaf k A).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro P ⟨p⟩ X Y r f g
    have hc := isColimitOfPreserves ((evaluation _ _).obj (op Y)) p.isColimit
    refine hc.hom_ext fun j => ?_
    have hn {Z W : Aᵒᵖ} (h : Z ⟶ W) : (p.diag.obj j).map h ≫ (p.ι.app j).app W =
        (p.ι.app j).app Z ≫ P.map h :=
      (p.ι.app j).naturality h
    change (p.ι.app j).app (op Y) ≫ P.map (r • f + g).op =
      (p.ι.app j).app (op Y) ≫ (r • P.map f.op + P.map g.op)
    rw [Preadditive.comp_add, Linear.comp_smul, ← hn, ← hn, ← hn, p.prop_diag_obj j r f g,
      Preadditive.add_comp, Linear.smul_comp]

end Closed

variable (k : Type w) [CommRing k] (A : Type w) [SmallCategory A] [Preadditive A] [Linear k A]

instance hasColimitsOfSize_leftModule : HasColimitsOfSize.{w, w} (LeftModule k A) where

/-- Evaluation of linear presheaves at an object preserves small colimits. -/
theorem preservesColimitsOfSize_evaluation_leftModule (X : A) :
    PreservesColimitsOfSize.{w, w}
      ((IsLinearPresheaf k A).ι ⋙ (evaluation Aᵒᵖ (ModuleCat.{w} k)).obj (op X)) := by
  have : PreservesColimitsOfSize.{w, w} (IsLinearPresheaf k A).ι := ⟨fun {J} _ => inferInstance⟩
  infer_instance

variable {A}

/-- The Yoneda lemma: the morphisms from the presheaf represented by `X` to a linear presheaf
`F` are the elements of `F(X)`, naturally in `F` and linearly. -/
noncomputable def yonedaModuleHomIso (X : A) :
    (linearCoyoneda k (LeftModule k A)).obj (op ((yonedaModule k A).obj X)) ≅
      (IsLinearPresheaf k A).ι ⋙ (evaluation Aᵒᵖ (ModuleCat.{w} k)).obj (op X) :=
  NatIso.ofComponents
    (fun F => LinearEquiv.toModuleIso
      { toFun := fun φ : (yonedaModule k A).obj X ⟶ F => (φ.hom.app (op X)).hom (𝟙 X)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun s => yonedaModuleDesc F s
        left_inv := fun _ => yonedaModule_hom_ext (yonedaModuleDesc_app_id F _)
        right_inv := fun s => yonedaModuleDesc_app_id F s })
    fun _ => rfl

/-- A representable linear presheaf is compact projective. -/
theorem isCompactProjective_yonedaModule (X : A) :
    IsCompactProjective k ((yonedaModule k A).obj X) :=
  have := preservesColimitsOfSize_evaluation_leftModule k A X
  preservesColimits_of_natIso (yonedaModuleHomIso k X).symm

variable (A)

/-- The representable linear presheaves form a strong generator. -/
theorem isStrongGenerator_ofObj_yonedaModule :
    (ObjectProperty.ofObj (yonedaModule k A).obj).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro F G φ ψ h
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
    refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    have e := congrArg (fun γ => (γ.hom.app a).hom (𝟙 a.unop))
      (h _ ⟨a.unop⟩ (yonedaModuleDesc F s))
    have e' : ((yonedaModuleDesc F s).hom.app a).hom (𝟙 a.unop) = s :=
      yonedaModuleDesc_app_id F s
    change (φ.hom.app a).hom (((yonedaModuleDesc F s).hom.app a).hom (𝟙 a.unop)) =
      (ψ.hom.app a).hom (((yonedaModuleDesc F s).hom.app a).hom (𝟙 a.unop)) at e
    rwa [e'] at e
  · intro F G i _ hi
    have hb (a : Aᵒᵖ) : IsIso (i.hom.app a) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun s t hst => ?_, fun t => ?_⟩
      · have e : yonedaModuleDesc F (X := a.unop) s ≫ i =
            yonedaModuleDesc F (X := a.unop) t ≫ i := by
          refine yonedaModule_hom_ext ?_
          change (i.hom.app a).hom (((yonedaModuleDesc F s).hom.app a).hom (𝟙 a.unop)) =
            (i.hom.app a).hom (((yonedaModuleDesc F t).hom.app a).hom (𝟙 a.unop))
          exact (congrArg _ (yonedaModuleDesc_app_id F s)).trans
            (hst.trans (congrArg _ (yonedaModuleDesc_app_id F t)).symm)
        have e' := congrArg (fun γ => (γ.hom.app a).hom (𝟙 a.unop)) ((cancel_mono i).1 e)
        exact (yonedaModuleDesc_app_id F s).symm.trans
          (e'.trans (yonedaModuleDesc_app_id F t))
      · obtain ⟨φ, hφ⟩ := hi _ ⟨a.unop⟩ (yonedaModuleDesc G (X := a.unop) t)
        refine ⟨(φ.hom.app a).hom (𝟙 a.unop), ?_⟩
        exact (congrArg (fun γ => (γ.hom.app a).hom (𝟙 a.unop)) hφ).trans
          (yonedaModuleDesc_app_id G t)
    have : IsIso i.hom := NatIso.isIso_of_isIso_app _
    exact (isIso_iff_of_reflects_iso i (IsLinearPresheaf k A).ι).1 this

/-- **Linear presheaves on a small linear category form a locally finitely presentable
category.** -/
theorem isLocallyFinitelyPresentable_leftModule :
    IsLocallyFinitelyPresentable.{w} (LeftModule k A) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj (yonedaModule k A).obj, inferInstance,
    isStrongGenerator_ofObj_yonedaModule k A, ?_⟩
  rintro _ ⟨X⟩
  exact PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k _
    (isCompactProjective_yonedaModule k X)

/-- Linear presheaves on a small linear category form a locally presentable category. -/
theorem isLocallyPresentable_leftModule : IsLocallyPresentable.{w} (LeftModule k A) :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable_leftModule k A⟩

end Linear

end CategoryTheory
