import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Composition of right derived functors on bounded below derived categories

For additive functors `F : C ⥤ D` and `G : D ⥤ E` and an isomorphism `F ⋙ G ≅ H` there is a
canonical morphism `R H ⟶ R F ⋙ R G`. It is an isomorphism when `F` carries injective objects
into a class adapted to `G`. For an exact functor, the right derived functor agrees with the
induced functor on derived categories.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]

section

variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- An additive functor commutes with the single functors to bounded below homotopy categories. -/
noncomputable def mapHomotopyCategoryPlusSingleFunctorIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D 0 :=
  ((HomotopyCategory.plus D).fullyFaithfulι.whiskeringRight C).preimageIso
    (isoWhiskerLeft (CochainComplex.singleFunctor C 0)
        (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
      isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0)
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)))

/-- The morphism from `(F X)[0]` to the right derived functor at `X[0]`. -/
noncomputable def toRightDerivedPlusSingle :
    F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⟶
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus :=
  whiskerRight (mapHomotopyCategoryPlusSingleFunctorIso F).inv DerivedCategory.Plus.Qh ≫
    whiskerLeft (HomotopyCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlusUnit

/-- Every object of the bounded below derived category is the image of a bounded below complex
of injective objects. -/
theorem exists_injective_Qh_iso (X : DerivedCategory.Plus C) :
    ∃ (L : CochainComplex.Plus (InjectiveObject C)),
      Nonempty (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)) ≅ X) := by
  obtain ⟨n, hn⟩ := X.property
  have : X.IsGE n := (X.isGE_ι_obj_iff n).1 hn
  obtain ⟨L, -, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X n
  exact ⟨L, ⟨e⟩⟩

end

section

variable {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ D} [F.Additive] {G : D ⥤ E} [G.Additive] {H : C ⥤ E} [H.Additive] (e : F ⋙ G ≅ H)

/-- The canonical morphism `R H ⟶ R F ⋙ R G` for `F ⋙ G ≅ H`. -/
noncomputable def rightDerivedPlusCompHom :
    H.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  H.rightDerivedFunctorPlus.rightDerivedDesc H.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C) _
    (whiskerRight (mapHomotopyCategoryPlusCompIso e).inv DerivedCategory.Plus.Qh ≫
      (associator _ _ _).hom ≫
      whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫
      (associator _ _ _).inv ≫
      whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
      (associator _ _ _).hom)

/-- The morphism `R H ⟶ R F ⋙ R G` is an isomorphism if `F` carries injective objects into a
class adapted to `G`. -/
theorem isIso_rightDerivedPlusCompHom [PreservesFiniteLimits G] {P : ObjectProperty D}
    (hP : IsAcyclicClass G P) (hF : ∀ (X : C) [Injective X], P (F.obj X)) :
    IsIso (rightDerivedPlusCompHom e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨L, ⟨i⟩⟩ := exists_injective_Qh_iso X
  rw [← NatTrans.isIso_app_iff_of_iso _ i]
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  let K := (HomotopyCategory.Plus.quotient C).obj I
  have h := H.rightDerivedFunctorPlus.rightDerived_fac_app H.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C) _
    (whiskerRight (mapHomotopyCategoryPlusCompIso e).inv DerivedCategory.Plus.Qh ≫
      (associator _ _ _).hom ≫
      whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫
      (associator _ _ _).inv ≫
      whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
      (associator _ _ _).hom) K
  have hH : IsIso (H.rightDerivedFunctorPlusUnit.app K) := inferInstanceAs (IsIso (_))
  have hF' : IsIso (F.rightDerivedFunctorPlusUnit.app K) := inferInstanceAs (IsIso (_))
  have hG : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K)) :=
    hP.isIso_rightDerivedFunctorPlusUnit_app (F.mapCochainComplexPlus.obj I)
      (fun n ↦ @hF _ (L.obj.X n).property)
  refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hH ?_ h
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app,
    associator_inv_app, Category.comp_id, Category.id_comp]
  infer_instance

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
  [EnoughInjectives C] [EnoughInjectives D] in
/-- The single functors to homotopy categories are compatible with composition of functors. -/
theorem mapHomotopyCategoryPlusSingleFunctorIso_comp (X : C) :
    (mapHomotopyCategoryPlusSingleFunctorIso H).inv.app X ≫
        (mapHomotopyCategoryPlusCompIso e).inv.app
          ((HomotopyCategory.Plus.singleFunctor C 0).obj X) =
      (HomotopyCategory.Plus.singleFunctor E 0).map (e.inv.app X) ≫
        (mapHomotopyCategoryPlusSingleFunctorIso G).inv.app (F.obj X) ≫
          G.mapHomotopyCategoryPlus.map ((mapHomotopyCategoryPlusSingleFunctorIso F).inv.app X) := by
  apply (HomotopyCategory.Plus.ι E).map_injective
  let S := HomologicalComplex.single C (ComplexShape.up ℤ) 0
  have h : (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).inv.app X ≫
      (mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).inv.app (S.obj X) =
      (HomologicalComplex.single E (ComplexShape.up ℤ) 0).map (e.inv.app X) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).inv.app (F.obj X) ≫
        (G.mapHomologicalComplex _).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app X) := by
    apply HomologicalComplex.from_single_hom_ext
    simp [S, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, -Functor.map_comp]
    erw [Category.assoc, e.inv.naturality, Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp,
      Iso.inv_hom_id_assoc]
    rfl
  have h' := congrArg (HomotopyCategory.quotient E (ComplexShape.up ℤ)).map h
  simp [mapHomotopyCategoryPlusSingleFunctorIso, mapHomotopyCategoryPlusCompIso,
    mapHomotopyCategoryCompIso] at h' ⊢
  refine (congrArg₂ (· ≫ ·) ?_ ?_).trans (h'.trans (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) ?_ ?_)))
  · exact Category.comp_id _
  · rfl
  · exact (Category.comp_id _).symm
  · exact congrArg _ (congrArg _ (Category.comp_id _).symm)

/-- The morphism from `(H X)[0]` to `R H` followed by `R H ⟶ R F ⋙ R G` is the composite of the
morphisms from `(G (F X))[0]` to `R G` and from `(F X)[0]` to `R F`. -/
theorem toRightDerivedPlusSingle_comp (X : C) :
    H.toRightDerivedPlusSingle.app X ≫
        (rightDerivedPlusCompHom e).app ((DerivedCategory.Plus.singleFunctor C 0).obj X) =
      (DerivedCategory.Plus.singleFunctor E 0).map (e.inv.app X) ≫
        G.toRightDerivedPlusSingle.app (F.obj X) ≫
        G.rightDerivedFunctorPlus.map (F.toRightDerivedPlusSingle.app X) := by
  have h := H.rightDerivedFunctorPlus.rightDerived_fac_app H.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C) _
    (whiskerRight (mapHomotopyCategoryPlusCompIso e).inv DerivedCategory.Plus.Qh ≫
      (associator _ _ _).hom ≫
      whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫
      (associator _ _ _).inv ≫
      whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
      (associator _ _ _).hom) ((HomotopyCategory.Plus.singleFunctor C 0).obj X)
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj X
  let a := (mapHomotopyCategoryPlusSingleFunctorIso H).inv.app X
  let c := (mapHomotopyCategoryPlusCompIso e).inv.app K
  let b := (mapHomotopyCategoryPlusSingleFunctorIso G).inv.app (F.obj X)
  let d := (mapHomotopyCategoryPlusSingleFunctorIso F).inv.app X
  have h' : H.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedPlusCompHom e).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map c ≫ G.rightDerivedFunctorPlusUnit.app
        (F.mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
    refine h.trans ?_
    simp [c, K]
  have hn : DerivedCategory.Plus.Qh.map (G.mapHomotopyCategoryPlus.map d) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K) =
      G.rightDerivedFunctorPlusUnit.app _ ≫
        G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map d) :=
    G.rightDerivedFunctorPlusUnit.naturality d
  have hid : DerivedCategory.Plus.Qh.map a ≫ DerivedCategory.Plus.Qh.map c =
      (DerivedCategory.Plus.singleFunctor E 0).map (e.inv.app X) ≫ DerivedCategory.Plus.Qh.map b ≫
        DerivedCategory.Plus.Qh.map (G.mapHomotopyCategoryPlus.map d) := by
    refine (DerivedCategory.Plus.Qh.map_comp a c).symm.trans ?_
    refine (congrArg DerivedCategory.Plus.Qh.map (mapHomotopyCategoryPlusSingleFunctorIso_comp e X)).trans ?_
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  change (DerivedCategory.Plus.Qh.map a ≫ H.rightDerivedFunctorPlusUnit.app K) ≫
      (rightDerivedPlusCompHom e).app (DerivedCategory.Plus.Qh.obj K) =
    (DerivedCategory.Plus.singleFunctor E 0).map (e.inv.app X) ≫
      (DerivedCategory.Plus.Qh.map b ≫ G.rightDerivedFunctorPlusUnit.app _) ≫
        G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map d ≫
          F.rightDerivedFunctorPlusUnit.app K)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (DerivedCategory.Plus.Qh.map a ≫ ·) h').trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ G.rightDerivedFunctorPlusUnit.app _ ≫
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) hid).trans ?_
  erw [Functor.map_comp G.rightDerivedFunctorPlus, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hn]
  rfl
end

section

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [EnoughInjectives C]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [EnoughInjectives C] in
/-- All objects form a class adapted to an exact functor. -/
theorem isAcyclicClass_top : IsAcyclicClass G (fun _ ↦ True) where
  of_isZero _ := trivial
  of_injective _ _ := trivial
  of_iso _ _ := trivial
  biprod _ _ := trivial
  epi_map hS _ := have := hS.epi_g; inferInstance
  of_shortExact _ _ _ := trivial

/-- The unit of the right derived functor of an exact functor is an isomorphism. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_exact : IsIso G.rightDerivedFunctorPlusUnit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  exact (isAcyclicClass_top G).isIso_rightDerivedFunctorPlusUnit_app L fun _ ↦ trivial

/-- For an exact functor `G`, the morphism from `(G X)[0]` to `R G` at `X[0]` is an isomorphism. -/
theorem isIso_toRightDerivedPlusSingle_of_exact : IsIso G.toRightDerivedPlusSingle := by
  have := isIso_rightDerivedFunctorPlusUnit_of_exact G
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  change IsIso (DerivedCategory.Plus.Qh.map
    ((mapHomotopyCategoryPlusSingleFunctorIso G).inv.app X) ≫ G.rightDerivedFunctorPlusUnit.app _)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (Functor.map_isIso DerivedCategory.Plus.Qh _) (NatIso.isIso_app_of_isIso _ _)

/-- The right derived functor of an exact functor is the functor that it induces on derived
categories. -/
noncomputable def rightDerivedPlusIsoMapDerivedCategory :
    G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory :=
  have := isIso_rightDerivedFunctorPlusUnit_of_exact G
  Localization.liftNatIso DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)
    (DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory) _ _
    ((associator _ _ _).symm ≪≫
      isoWhiskerRight (asIso G.rightDerivedFunctorPlusUnit).symm DerivedCategory.Plus.ι ≪≫
      associator _ _ _ ≪≫
      isoWhiskerLeft G.mapHomotopyCategoryPlus (DerivedCategory.Plus.QhCompιIsoιCompQh D) ≪≫
      isoWhiskerLeft (HomotopyCategory.Plus.ι C) G.mapDerivedCategoryFactorsh.symm ≪≫
      isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C).symm G.mapDerivedCategory ≪≫
      associator _ _ _)

end

section

variable [EnoughInjectives C] (G : C ⥤ D) [G.Additive]

/-- At an injective object `I`, the morphism from `(G I)[0]` to `R G` at `I[0]` is an
isomorphism. -/
theorem isIso_toRightDerivedPlusSingle_app (I : C) [hI : Injective I] :
    IsIso (G.toRightDerivedPlusSingle.app I) := by
  let Q : InjectiveObject C := ⟨I, hI⟩
  let L : CochainComplex.Plus (InjectiveObject C) :=
    ⟨(CochainComplex.singleFunctor (InjectiveObject C) 0).obj Q, 0, inferInstance⟩
  let e : (HomotopyCategory.Plus.singleFunctor C 0).obj I ≅
      (HomotopyCategory.Plus.quotient C).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) :=
    (HomotopyCategory.plus C).isoMk ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (InjectiveObject.ι C)
        (ComplexShape.up ℤ) 0).app Q).symm)
  have h : IsIso (G.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) := by
    rw [NatTrans.isIso_app_iff_of_iso _ e]
    exact inferInstanceAs (IsIso (_))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (Functor.map_isIso DerivedCategory.Plus.Qh _) h

/-- The cohomology of `R G` at an injective object `I` in degree zero is `G I`, and vanishes in
other degrees. -/
theorem nonempty_homology_rightDerivedPlus_single_iso (I : C) [Injective I] (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor D i).obj
        (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor C 0).obj I))) ≅
      ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj (G.obj I)).homology i) := by
  have := isIso_toRightDerivedPlusSingle_app G I
  exact ⟨(DerivedCategory.homologyFunctor D i).mapIso
      (DerivedCategory.Plus.ι.mapIso (asIso (G.toRightDerivedPlusSingle.app I)).symm ≪≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors D i).app _⟩

/-- If `G` does not vanish on some injective object, its right derived functor has nonzero
cohomology in degree zero there. -/
theorem not_isZero_homology_rightDerivedPlus_single (I : C) [Injective I]
    (h : ¬ IsZero (G.obj I)) :
    ¬ IsZero ((DerivedCategory.homologyFunctor D 0).obj
      (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor C 0).obj I)))) := by
  intro h'
  obtain ⟨e⟩ := nonempty_homology_rightDerivedPlus_single_iso G I 0
  exact h ((h'.of_iso e.symm).of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (G.obj I)).symm)

end

end CategoryTheory.Functor
