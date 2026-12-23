import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.DerivedCategory

/-!
# Right derived functors and the total right derived functor

The right derived functors of an additive functor on an abelian category with enough injective
objects are the cohomology of the total right derived functor on the objects in degree zero. This
isomorphism is natural.

## Main definition

* `ComplementaryLemmas.rightDerivedPlusHomologyIso G n`: the natural isomorphism.
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace ComplementaryLemmas

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D]

/-- An injective resolution, as an object of the homotopy category. -/
abbrev resolutionPlus {X : C} (I : InjectiveResolution X) : HomotopyCategory.Plus C :=
  (HomotopyCategory.Plus.quotient C).obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj (injectiveComplex I))

/-- The map of injective resolutions, in the homotopy category. -/
abbrev resolutionPlusMap {X Y : C} {f : X ⟶ Y} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (φ : InjectiveResolution.Hom I J f) :
    resolutionPlus I ⟶ resolutionPlus J :=
  (HomotopyCategory.Plus.quotient C).map (ObjectProperty.homMk φ.hom')

/-- In the derived category, an object is its injective resolution. -/
def singlePlusResolutionIso {X : C} (I : InjectiveResolution X) :
    (Plus.singleFunctor C 0).obj X ≅ Plus.Qh.obj (resolutionPlus I) :=
  Plus.ι.preimageIso ((Plus.singleFunctorιIso C 0).app X ≪≫
    (DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫ asIso (DerivedCategory.Q.map I.ι') ≪≫
      ((DerivedCategory.quotientCompQhIso C).app I.cochainComplex).symm)

theorem singlePlusResolutionIso_naturality {X Y : C} {f : X ⟶ Y} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (φ : InjectiveResolution.Hom I J f) :
    (Plus.singleFunctor C 0).map f ≫ (singlePlusResolutionIso J).hom =
      (singlePlusResolutionIso I).hom ≫ Plus.Qh.map (resolutionPlusMap φ) := by
  apply Plus.ι.map_injective
  have h₁ := (Plus.singleFunctorιIso C 0).hom.naturality f
  have h₂ := (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality f
  have h₃ := congrArg DerivedCategory.Q.map φ.ι'_comp_hom'
  have h₄ := quotientCompQhIso_inv_naturality φ.hom'
  have h {Z : C} (I : InjectiveResolution Z) : Plus.ι.map (singlePlusResolutionIso I).hom =
      (Plus.singleFunctorιIso C 0).hom.app Z ≫
        (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Z ≫ DerivedCategory.Q.map I.ι' ≫
          (quotientCompQhIso C).inv.app I.cochainComplex :=
    Plus.ι.map_preimage _
  rw [Functor.map_comp, Functor.map_comp, h, h]
  have h₅ : Q.map ((CochainComplex.singleFunctor C 0).map f) ≫ Q.map J.ι' ≫
      (quotientCompQhIso C).inv.app J.cochainComplex =
    Q.map I.ι' ≫ (quotientCompQhIso C).inv.app I.cochainComplex ≫
      Plus.ι.map (Plus.Qh.map (resolutionPlusMap φ)) := by
    rw [Functor.map_comp, Functor.map_comp] at h₃
    exact ((reassoc_of% h₃) _).symm.trans (congrArg (_ ≫ ·) h₄)
  refine ((reassoc_of% h₁) _).trans ((congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans
    (congrArg (_ ≫ ·) h₅))).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm

variable [EnoughInjectives C] (G : C ⥤ D) [G.Additive] (n : ℕ)

/-- The cohomology of the total right derived functor, from an injective resolution. -/
def homologyResolutionIso {X : C} (I : InjectiveResolution X) : (Plus.homologyFunctor D n).obj
    (G.rightDerivedFunctorPlus.obj (Plus.Qh.obj (resolutionPlus I))) ≅
      ((G.mapHomologicalComplex _).obj I.cocomplex).homology n :=
  (Plus.homologyFunctor D n).mapIso (asIso (G.rightDerivedFunctorPlusUnit.app _)).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso D).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    (HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso G I.cocomplex
      ComplexShape.embeddingUpNat) _) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl

theorem homologyResolutionIso_naturality {X Y : C} {f : X ⟶ Y} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (φ : InjectiveResolution.Hom I J f) :
    (Plus.homologyFunctor D n).map (G.rightDerivedFunctorPlus.map
        (Plus.Qh.map (resolutionPlusMap φ))) ≫ (homologyResolutionIso G n J).hom =
      (homologyResolutionIso G n I).hom ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ.hom) n := by
  let ψ := resolutionPlusMap φ
  let e := ComplexShape.embeddingUpNat
  let χ := (G.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.extendMap φ.hom e)
  let η := G.rightDerivedFunctorPlusUnit
  have h₁ : CommSq (asIso (η.app (resolutionPlus I))).hom
      (Plus.Qh.map (G.mapHomotopyCategoryPlus.map ψ))
      (G.rightDerivedFunctorPlus.map (Plus.Qh.map ψ)) (asIso (η.app (resolutionPlus J))).hom :=
    ⟨(η.naturality ψ).symm⟩
  have h₂ := CommSq.mk ((quotientCompQhIso D).hom.naturality χ).symm
  have h₃ := CommSq.mk ((homologyFunctorFactors D n).hom.naturality χ).symm
  have h₄ := CommSq.map (F := HomologicalComplex.homologyFunctor D (.up ℤ) n)
    ⟨(HomologicalComplex.mapExtendIso_hom_naturality G e φ.hom).symm⟩
  have h₅ := CommSq.mk (HomologicalComplex.extendHomologyIso_hom_naturality
    ((G.mapHomologicalComplex _).map φ.hom) e (j := n) (j' := n) rfl).symm
  exact ((h₁.horiz_inv.map (Plus.homologyFunctor D n)).horiz_comp
    ((h₂.map (DerivedCategory.homologyFunctor D n)).horiz_comp
      (h₃.horiz_comp (h₄.horiz_comp h₅)))).w.symm

/-- The right derived functors are the cohomology of the total right derived functor on the objects
in degree zero. -/
def rightDerivedPlusHomologyIso :
    Plus.singleFunctor C 0 ⋙ G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n ≅
      G.rightDerived n :=
  NatIso.ofComponents (fun X ↦
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n).mapIso
      (singlePlusResolutionIso (injectiveResolution X)) ≪≫
        homologyResolutionIso G n (injectiveResolution X) ≪≫
          ((injectiveResolution X).isoRightDerivedObj G n).symm) fun {X Y} f ↦ by
    let φ : (injectiveResolution X).Hom (injectiveResolution Y) f :=
      ⟨InjectiveResolution.desc f _ _, (InjectiveResolution.desc_commutes_zero f _ _).trans
        (congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero f).symm)⟩
    have h₁ := (CommSq.mk (singlePlusResolutionIso_naturality φ).symm).map
      (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n)
    have h₂ := CommSq.mk (homologyResolutionIso_naturality G n φ).symm
    have h₃ := CommSq.mk (InjectiveResolution.isoRightDerivedObj_inv_naturality f _ _ φ.hom
      (InjectiveResolution.desc_commutes_zero f _ _) G n)
    exact (h₁.horiz_comp (h₂.horiz_comp h₃)).w.symm

end ComplementaryLemmas
