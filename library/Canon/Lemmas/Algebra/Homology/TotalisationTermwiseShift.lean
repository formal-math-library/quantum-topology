import Canon.Lemmas.Algebra.Homology.TotalisationDerivedComposite
import Canon.Lemmas.Algebra.Homology.TotalisationTermwise
import Canon.Lemmas.Algebra.Homology.TotalisationSingle
import Canon.Lemmas.ComplementaryLemmas.HomotopyRealization
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.OppositeShift

/-!
# Totalisations resolving a functor, and shifts

The comparison of a totalisation that resolves an exact functor with this functor applied termwise
commutes with shifts, and on objects in degree zero it is the augmentation.

## Main definitions

* `HomologicalComplex₂.derivedTotalisationSingleIso`: the value on an object in degree zero.

## Main results

* `HomologicalComplex₂.commShift_derivedTotalisationIsoMap`
* `HomologicalComplex₂.derivedTotalisationIsoMap_hom_app_single`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]
  [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]

/-- On an object in degree zero the comparison with the termwise functor is the augmentation. -/
theorem totalisationMap_comp_totalisationSingleIso {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive]
    (G : A ⥤ B) [G.Additive] (τ : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0) (M : A) :
    (totalisationMap τ).app ((HomologicalComplex.single A (up ℤ) 0).obj M) ≫
      (totalisationSingleIso G).hom.app _ ≫
        (HomologicalComplex.singleMapHomologicalComplex G (up ℤ) 0).hom.app M =
      (totalisationOnSingleIso Φ).hom.app M ≫ τ.app M := by
  ext n
  by_cases hn : n = 0
  · subst hn
    refine total.hom_ext _ fun p q h => ?_
    change p + q = 0 at h
    by_cases hp : p = 0
    · subst hp
      obtain rfl : q = 0 := by omega
      let σ : (((HomologicalComplex.single A (up ℤ) 0).obj M).X 0) ⟶ M :=
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom
      let s (N : B) := HomologicalComplex.singleObjXSelf (up ℤ) 0 N
      let K := (ofColumn Φ).obj M
      let L := (G.mapHomologicalComplex (up ℤ)).obj ((HomologicalComplex.single A (up ℤ) 0).obj M)
      have hl : K.ιTotal (up ℤ) 0 0 0 h ≫ ((totalisationMap τ).app
          ((HomologicalComplex.single A (up ℤ) 0).obj M)).f 0 ≫ (totalOfRowIso L).hom.f 0 =
          (τ.app _).f 0 ≫ (s (L.X 0)).hom := by
        refine (ιTotal_map_assoc _ _ _ _ _ _ _ _ _).trans ?_
        exact congrArg ((τ.app _).f 0 ≫ ·) (ι_totalOfRowIso_hom_f L 0)
      have hr : K.ιTotal (up ℤ) 0 0 0 h ≫ ((totalisationOnSingleIso Φ).hom.app M).f 0 =
          (Φ.map σ).f 0 := by
        have e₁ := ιTotal_totalFlipIso_f_inv K (up ℤ) 0 0 0 h
        have e₂ := ιTotal_map _ _ (flipSingleIso Φ M).hom (up ℤ) 0 0 0 h
        have e₃ : ((ofRow B).obj (Φ.obj M)).ιTotal (up ℤ) 0 0 0 h ≫
            (totalOfRowIso (Φ.obj M)).hom.f 0 = (s ((Φ.obj M).X 0)).hom :=
          ι_totalOfRowIso_hom_f _ 0
        have e₄ : ((flipSingleIso Φ M).hom.f 0).f 0 = (Φ.map σ).f 0 ≫ (s ((Φ.obj M).X 0)).inv :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self
            (Φ ⋙ HomologicalComplex.eval B (up ℤ) 0) (up ℤ) 0 M
        rw [show ComplexShape.σ (up ℤ) (up ℤ) (up ℤ) 0 0 = 1 from rfl, one_smul] at e₁
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃).trans ?_)
        refine (congrArg (· ≫ (s ((Φ.obj M).X 0)).hom) e₄).trans ?_
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
      have e₅ : ((HomologicalComplex.singleMapHomologicalComplex G (up ℤ) 0).hom.app M).f 0 =
          G.map σ ≫ (s (G.obj M)).inv :=
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self G (up ℤ) 0 M
      have e₆ : ((HomologicalComplex.single B (up ℤ) 0).map (G.map σ)).f 0 =
          (s _).hom ≫ G.map σ ≫ (s _).inv := HomologicalComplex.single_map_f_self _ _ _
      refine Eq.trans (b := (Φ.map σ).f 0 ≫ (τ.app M).f 0) ?_
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr)).symm
      refine Eq.trans ?_ (HomologicalComplex.congr_hom (τ.naturality σ) 0).symm
      refine Eq.trans ?_ (congrArg ((τ.app _).f 0 ≫ ·) e₆).symm
      refine Eq.trans ?_ ((congrArg (· ≫ _) hl).trans ((Category.assoc _ _ _).trans
        (congrArg (fun z => (τ.app _).f 0 ≫ (s _).hom ≫ z) e₅)))
      exact (congrArg (K.ιTotal (up ℤ) 0 0 0 h ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm
    · exact ((HomologicalComplex.eval B (up ℤ) q).map_isZero (Φ.map_isZero
        (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M p hp))).eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 (G.obj M) n hn).eq_of_tgt _ _

variable [HasDerivedCategory A] [HasDerivedCategory B] {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0)
  (hτ : ∀ L, QuasiIso ((totalisationMap τ).app L))
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))

/-- The comparison on complexes. -/
theorem whiskerLeft_derivedTotalisationIsoMap :
    Functor.whiskerLeft DerivedCategory.Q (derivedTotalisationIsoMap G τ hτ h).hom =
      (derivedTotalisationFactors Φ h).hom ≫ Functor.whiskerRight (totalisationMap τ) _ ≫
        Functor.whiskerRight (totalisationSingleIso G).hom _ ≫ G.mapDerivedCategoryFactors.inv := by
  ext K
  exact (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))

attribute [local instance] ComplementaryLemmas.commShift_mapHomologicalComplex

/-- **The comparison with the termwise functor commutes with shifts.** -/
theorem commShift_derivedTotalisationIsoMap :
    NatTrans.CommShift (derivedTotalisationIsoMap G τ hτ h).hom ℤ := by
  have : NatTrans.CommShift (totalisationMap τ) ℤ := inferInstance
  have : NatTrans.CommShift
      (Functor.whiskerLeft DerivedCategory.Q (derivedTotalisationIsoMap G τ hτ h).hom) ℤ := by
    rw [whiskerLeft_derivedTotalisationIsoMap]
    infer_instance
  exact NatTrans.commShift_of_whiskerLeft DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) _

private theorem assoc₄ {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ : D} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) {f : X₃ ⟶ X₅} (h : d ≫ e = f) :
    (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ f := by
  simp [h]

private theorem strip_ids {C D : Type*} [Category C] [Category D] (L : C ⥤ D) {Z : C}
    {Z₁ Z₂ Z₃ : D} (a : L.obj Z ⟶ Z₁) (b : Z₁ ⟶ Z₂) (c : Z₂ ⟶ Z₃) :
    (L.map (𝟙 Z) ≫ 𝟙 _ ≫ a ≫ 𝟙 _ ≫ b) ≫ c = a ≫ b ≫ c := by
  simp

/-- The derived totalisation of an object in degree zero is the complex of the object. -/
def derivedTotalisationSingleIso :
    DerivedCategory.singleFunctor A 0 ⋙ derivedTotalisation Φ h ≅ Φ ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (derivedTotalisationFactors Φ h) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (totalisationOnSingleIso Φ) _

/-- **On an object in degree zero the comparison is the augmentation.** -/
theorem derivedTotalisationIsoMap_hom_app_single (M : A) :
    (derivedTotalisationIsoMap G τ hτ h).hom.app ((DerivedCategory.singleFunctor A 0).obj M) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app M =
      (derivedTotalisationSingleIso h).hom.app M ≫ DerivedCategory.Q.map (τ.app M) := by
  have e := NatTrans.congr_app (whiskerLeft_derivedTotalisationIsoMap G τ hτ h)
    ((HomologicalComplex.single A (up ℤ) 0).obj M)
  have e' := congrArg DerivedCategory.Q.map (totalisationMap_comp_totalisationSingleIso G τ M)
  simp only [Functor.map_comp] at e'
  exact (congrArg (· ≫ _) e).trans ((assoc₄ _ _ _ _ _
    (G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)).trans
      ((congrArg ((derivedTotalisationFactors Φ h).hom.app _ ≫ ·) e').trans
        (strip_ids (derivedTotalisation Φ h) _ _ _).symm))

end HomologicalComplex₂

end
