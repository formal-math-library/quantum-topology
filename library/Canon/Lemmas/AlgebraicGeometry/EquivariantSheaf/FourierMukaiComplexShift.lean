/-
Shifts and connecting maps of transforms on complexes.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ConnectingMaps
import Canon.Lemmas.Algebra.Homology.TotalConnectingMaps
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalCommShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiComplex

/-!
# Shifts and connecting maps of transforms on complexes

The transform of a complex of kernels on complexes commutes with shifts, respects connecting maps,
and induces the transform compatibly with shifts.

## Main definitions and results

* `GradedRingDiagram.fourierMukaiComplexCommShift`
* `GradedRingDiagram.fourierMukaiComplexNatIso`, commuting with shifts
* `GradedRingDiagram.mapsConnectingMaps_fourierMukaiComplex`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace CategoryTheory.NatTrans

variable {C₁ C₂ C₃ C₄ C₅ D₁ D₂ D₃ D₄ D₅ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* C₅] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄]
  [Category* D₅] {A : Type*} [AddMonoid A] [HasShift C₁ A] [HasShift C₂ A] [HasShift C₃ A]
  [HasShift C₄ A] [HasShift C₅ A] [HasShift D₁ A] [HasShift D₂ A] [HasShift D₃ A] [HasShift D₄ A]
  [HasShift D₅ A] {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄} {L₅ : C₅ ⥤ D₅}
  [L₁.CommShift A] [L₂.CommShift A] [L₃.CommShift A] [L₄.CommShift A] [L₅.CommShift A]
  {F₁ : D₁ ⥤ D₂} {F₂ : D₂ ⥤ D₃} {F₃ : D₃ ⥤ D₄} {F₄ : D₄ ⥤ D₅} [F₁.CommShift A] [F₂.CommShift A]
  [F₃.CommShift A] [F₄.CommShift A] {G₁ : C₁ ⥤ C₂} {G₂ : C₂ ⥤ C₃} {G₃ : C₃ ⥤ C₄}
  {G₄ : C₄ ⥤ C₅} [G₁.CommShift A] [G₂.CommShift A] [G₃.CommShift A] [G₄.CommShift A]
  {G : C₁ ⥤ C₅} [G.CommShift A]

/-- A comparison of composites put together from comparisons of the steps commutes with shifts if
these do. -/
theorem commShift_of_steps (e₁ : L₁ ⋙ F₁ ≅ G₁ ⋙ L₂) (e₂ : L₂ ⋙ F₂ ≅ G₂ ⋙ L₃)
    (e₃ : L₃ ⋙ F₃ ≅ G₃ ⋙ L₄) (e₄ : L₄ ⋙ F₄ ≅ G₄ ⋙ L₅) (i : G₁ ⋙ (G₂ ⋙ G₃) ⋙ G₄ ≅ G)
    [NatTrans.CommShift e₁.hom A] [NatTrans.CommShift e₂.hom A] [NatTrans.CommShift e₃.hom A]
    [NatTrans.CommShift e₄.hom A] [NatTrans.CommShift i.hom A]
    (β : L₁ ⋙ F₁ ⋙ (F₂ ⋙ F₃) ⋙ F₄ ⟶ G ⋙ L₅)
    (hβ : ∀ X, β.app X = F₄.map (F₃.map (F₂.map (e₁.hom.app X) ≫ e₂.hom.app (G₁.obj X)) ≫
      e₃.hom.app (G₂.obj (G₁.obj X))) ≫ e₄.hom.app (G₃.obj (G₂.obj (G₁.obj X))) ≫
        L₅.map (i.hom.app X)) :
    NatTrans.CommShift β A := by
  have h : β = (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e₁.hom ((F₂ ⋙ F₃) ⋙ F₄) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G₁ ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight ((Functor.associator _ _ _).inv ≫
          Functor.whiskerRight e₂.hom F₃ ≫ (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft G₂ e₃.hom ≫ (Functor.associator _ _ _).inv) F₄ ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (G₂ ⋙ G₃) e₄.hom ≫
            (Functor.associator _ _ _).inv) ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight i.hom L₅ := by
    ext X
    simp [hβ]
  rw [h]
  set_option synthInstance.maxSize 400 in infer_instance

end CategoryTheory.NatTrans

namespace AlgebraicGeometry.GradedRingDiagram

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- The external product with a fixed complex commutes with shifts as a totalisation does. -/
@[implicit_reducible]
def externalTotalFlipCommShift (L : CochainComplex Y.Modules ℤ) :
    ((externalTotal X Y).flip.obj L).CommShift ℤ :=
  Functor.CommShift.ofIso (externalRightIso L) ℤ

attribute [local instance] externalTotalFlipCommShift

/-- On complexes the derived external product with a fixed complex is the total one, compatibly
with shifts. -/
theorem commShift_derivedExternalProductFlipIso (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (derivedExternalProductFlipIso X L).hom ℤ := by
  have := Functor.CommShift.ofIso_compatibility (externalRightIso (X := X) L) ℤ
  have := commShift_derivedExternalRightTotalIso X Y L
  have h : (derivedExternalProductFlipIso X L).hom =
      Functor.whiskerLeft DerivedCategory.Q (derivedExternalRightTotalIso X Y L).inv ≫
        (HomologicalComplex₂.derivedTotalisationFactors (externalRight (X := X) L)
          (isInvertedBy_externalRight X Y L)).hom ≫
          Functor.whiskerRight (externalRightIso L).hom DerivedCategory.Q := by
    ext K
    let _ : Localization.Lifting DerivedCategory.Q
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
        ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
      ⟨derivedExternalProductFlipIso X L⟩
    have he : (derivedExternalRightTotalIso X Y L).hom.app (DerivedCategory.Q.obj K) =
        (HomologicalComplex₂.derivedTotalisationFactors (externalRight (X := X) L)
          (isInvertedBy_externalRight X Y L)).hom.app K ≫
          DerivedCategory.Q.map ((externalRightIso L).hom.app K) ≫
            (derivedExternalProductFlipIso X L).inv.app K :=
      Localization.liftNatTrans_app ..
    refine (cancel_epi ((derivedExternalRightTotalIso X Y L).hom.app _)).1 ?_
    refine Eq.trans ?_ ((derivedExternalRightTotalIso X Y L).hom_inv_id_app_assoc _ _).symm
    rw [he]
    simp
  rw [h]
  infer_instance

end Products

section Transform

attribute [local instance] externalTotalFlipCommShift

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : CochainComplex (X.prod Y).Modules ℤ)

/-- The transform on complexes as a composite, bracketed as the transform is. -/
def fourierMukaiComplexObjIso :
    pullbackComplex (Map.fst X Y) ⋙ ((externalTotal (X.prod Y) (X.prod Y)).flip.obj P ⋙
      pullbackComplex (Map.diagonal (X.prod Y))) ⋙ pushforwardComplex X Y ≅
        (fourierMukaiComplex X Y).obj P :=
  Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.pullPushObjIso (𝟭 _) (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
      (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y) P

/-- The transform on complexes commutes with shifts as the composite does. -/
@[implicit_reducible]
def fourierMukaiComplexCommShift : ((fourierMukaiComplex X Y).obj P).CommShift ℤ :=
  Functor.CommShift.ofIso (fourierMukaiComplexObjIso X Y P) ℤ

attribute [local instance] fourierMukaiComplexCommShift

/-- **The transform on complexes induces the transform, as functors of the object.** -/
def fourierMukaiComplexNatIso :
    DerivedCategory.Q ⋙ (fourierMukai X Y).obj (DerivedCategory.Q.obj P) ≅
      (fourierMukaiComplex X Y).obj P ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fourierMukaiComplexIso X Y P) fun g =>
    fourierMukaiComplexIso_naturality_right X Y P g

@[simp]
theorem fourierMukaiComplexNatIso_hom_app (L : CochainComplex X.Modules ℤ) :
    (fourierMukaiComplexNatIso X Y P).hom.app L = (fourierMukaiComplexIso X Y P L).hom :=
  rfl

/-- The comparison with the transform on complexes, step by step. -/
theorem fourierMukaiComplexIso_hom (L : CochainComplex X.Modules ℤ) :
    (fourierMukaiComplexIso X Y P L).hom =
    (derivedPushforwardSnd X Y).map ((derivedPullback (Map.diagonal _)).map
      (((derivedExternalProduct (X.prod Y) (X.prod Y)).flip.obj (DerivedCategory.Q.obj P)).map
          ((pullbackFactors (Map.fst X Y)).hom.app L) ≫
        (derivedExternalProductFlipIso (X.prod Y) P).hom.app _) ≫
      (pullbackFactors (Map.diagonal (X.prod Y))).hom.app _) ≫
        (CochainComplex.descendFactors (pushforwardComplex X Y)).hom.app _ := by
  have hρ : ((DerivedCategory.Q (C := (X.prod Y).Modules)).rightUnitor ≪≫
      DerivedCategory.Q.leftUnitor.symm).hom.app P = 𝟙 (DerivedCategory.Q.obj P) :=
    Category.id_comp _
  let T := derivedExternalProduct (X.prod Y) (X.prod Y)
  let u := (pullbackFactors (Map.fst X Y)).hom.app L
  refine congrArg (fun t => (derivedPushforwardSnd X Y).map
    ((derivedPullback (Map.diagonal _)).map ((T.map u).app (DerivedCategory.Q.obj P) ≫ t) ≫
      (pullbackFactors (Map.diagonal (X.prod Y))).hom.app _) ≫
        (CochainComplex.descendFactors (pushforwardComplex X Y)).hom.app _) ?_
  exact (congrArg (fun t => (T.obj _).map t ≫ _) hρ).trans
    ((congrArg (· ≫ _) ((T.obj _).map_id _)).trans (Category.id_comp _))

/-- **The comparison with the transform on complexes commutes with shifts.** -/
theorem commShift_fourierMukaiComplexNatIso :
    NatTrans.CommShift (fourierMukaiComplexNatIso X Y P).hom ℤ := by
  have := Functor.CommShift.ofIso_compatibility (fourierMukaiComplexObjIso X Y P) ℤ
  have := commShift_derivedExternalProductFlipIso (X.prod Y) (X.prod Y) P
  have hb {P' Q' : Type} [Preorder P'] [Preorder Q'] {X' : GradedRingDiagram P'}
      {Y' : GradedRingDiagram Q'} (φ : Map X' Y') :
      NatTrans.CommShift (pullbackFactors φ).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (HomologicalComplex₂.derivedTotalisationFactors
      (Linear.RightModule.bar φ.bimodule)
      (Linear.RightModule.isInvertedBy_totalisation_bar φ.bimodule)).hom ℤ)
  have := hb (Map.fst X Y)
  have := hb (Map.diagonal (X.prod Y))
  let d : DerivedCategory.Q ⋙ derivedPushforwardSnd X Y ≅
      pushforwardComplex X Y ⋙ DerivedCategory.Q :=
    CochainComplex.descendFactors (pushforwardComplex X Y)
  have : NatTrans.CommShift d.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift
      (CochainComplex.descendFactors (pushforwardComplex X Y)).hom ℤ)
  refine NatTrans.commShift_of_steps (pullbackFactors (Map.fst X Y))
    (derivedExternalProductFlipIso (X.prod Y) P) (pullbackFactors (Map.diagonal (X.prod Y)))
    d (fourierMukaiComplexObjIso X Y P) _
    fun L => ?_
  have hi : (fourierMukaiComplexObjIso X Y P).hom.app L = 𝟙 _ :=
    Category.id_comp _
  exact (fourierMukaiComplexIso_hom X Y P L).trans (congrArg (fun t => _ ≫ t)
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      ((DerivedCategory.Q.map_id _).symm.trans (congrArg (DerivedCategory.Q.map ·) hi.symm)))))

/-- **The transform on complexes respects connecting maps.** -/
theorem mapsConnectingMaps_fourierMukaiComplex :
    CochainComplex.MapsConnectingMaps ((fourierMukaiComplex X Y).obj P) :=
  have := Functor.CommShift.ofIso_compatibility (fourierMukaiComplexObjIso X Y P) ℤ
  have := Functor.CommShift.ofIso_compatibility (externalRightIso (X := X.prod Y) P) ℤ
  ((HomologicalComplex₂.mapsConnectingMaps_totalisation _).comp
    ((((HomologicalComplex₂.mapsConnectingMaps_totalisation
      (externalRight (X := X.prod Y) P)).of_iso (externalRightIso P)).comp
        (HomologicalComplex₂.mapsConnectingMaps_totalisation _)).comp
          (AlternatingCech.mapsConnectingMaps_totalOn _ _))).of_iso
      (fourierMukaiComplexObjIso X Y P)

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
