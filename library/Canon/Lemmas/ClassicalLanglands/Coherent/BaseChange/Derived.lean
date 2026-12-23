import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition

/-!
# Components of the comparison maps of right derived functors at complexes

On the image of a bounded below complex, the comparison `R H ⟶ R F ⋙ R G` and the identification
of the right derived functor of an exact functor with the induced functor on derived categories
are given by the units of the derived functors.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]

section

variable {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ D} [F.Additive] {G : D ⥤ E} [G.Additive] {H : C ⥤ E} [H.Additive] (e : F ⋙ G ≅ H)

/-- The comparison `R H ⟶ R F ⋙ R G` on the image of a complex. -/
theorem unit_rightDerivedPlusCompHom (K : HomotopyCategory.Plus C) :
    H.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedPlusCompHom e).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso e).inv.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  rw [rightDerivedPlusCompHom, rightDerived_fac_app]
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The map `R G (M[0]) ⟶ R H (N[0])` induced by `u : M ⟶ F N` and `F ⋙ G ≅ H`, computed on
complexes with a quasi-isomorphism from `M[0]` and from `N[0]` and a map lifting `u`. -/
theorem unit_map_toRightDerivedPlusSingle [IsIso (rightDerivedPlusCompHom e)] {M : D} {N : C}
    (u : M ⟶ F.obj N) {K : HomotopyCategory.Plus D} {L : HomotopyCategory.Plus C}
    (a : (HomotopyCategory.Plus.singleFunctor D 0).obj M ⟶ K)
    (b : (HomotopyCategory.Plus.singleFunctor C 0).obj N ⟶ L)
    [IsIso (DerivedCategory.Plus.Qh.map a)] [IsIso (DerivedCategory.Plus.Qh.map b)]
    (θ : K ⟶ F.mapHomotopyCategoryPlus.obj L)
    (hθ : a ≫ θ = (HomotopyCategory.Plus.singleFunctor D 0).map u ≫
      (mapHomotopyCategoryPlusSingleFunctorIso F).inv.app N ≫ F.mapHomotopyCategoryPlus.map b) :
    G.rightDerivedFunctorPlusUnit.app K ≫
        G.rightDerivedFunctorPlus.map (CategoryTheory.inv (DerivedCategory.Plus.Qh.map a)) ≫
        G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor D 0).map u ≫
          F.toRightDerivedPlusSingle.app N) ≫
        (CategoryTheory.inv (rightDerivedPlusCompHom e)).app _ =
      DerivedCategory.Plus.Qh.map (G.mapHomotopyCategoryPlus.map θ ≫
          (mapHomotopyCategoryPlusCompIso e).hom.app L) ≫
        H.rightDerivedFunctorPlusUnit.app L ≫
        H.rightDerivedFunctorPlus.map (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b)) := by
  have h1 : ((DerivedCategory.Plus.singleFunctor D 0).map u ≫ F.toRightDerivedPlusSingle.app N) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map b) =
        DerivedCategory.Plus.Qh.map a ≫ DerivedCategory.Plus.Qh.map θ ≫
          F.rightDerivedFunctorPlusUnit.app L := by
    rw [← Functor.map_comp_assoc, hθ]
    simp only [Functor.map_comp, Category.assoc]
    erw [F.rightDerivedFunctorPlusUnit.naturality b]
    have hsingle : DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor D 0).map u) =
        (DerivedCategory.Plus.singleFunctor D 0).map u := rfl
    have happ : F.toRightDerivedPlusSingle.app N =
        DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusSingleFunctorIso F).inv.app N) ≫
          F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.singleFunctor C 0).obj N) := rfl
    rw [happ, hsingle]
    simp only [Category.assoc]
    rfl
  have h2 : G.rightDerivedFunctorPlusUnit.app K ≫
      G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map θ) =
        DerivedCategory.Plus.Qh.map (G.mapHomotopyCategoryPlus.map θ) ≫
          G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj L) :=
    (G.rightDerivedFunctorPlusUnit.naturality θ).symm
  have h3 := unit_rightDerivedPlusCompHom e L
  have hb := (CategoryTheory.inv (rightDerivedPlusCompHom e)).naturality
    (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b))
  have h1' : (DerivedCategory.Plus.singleFunctor D 0).map u ≫ F.toRightDerivedPlusSingle.app N =
      DerivedCategory.Plus.Qh.map a ≫ DerivedCategory.Plus.Qh.map θ ≫
        F.rightDerivedFunctorPlusUnit.app L ≫ F.rightDerivedFunctorPlus.map
          (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b)) := by
    have h1'' := h1 =≫ F.rightDerivedFunctorPlus.map
      (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b))
    simp only [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id] at h1''
    erw [Category.comp_id] at h1''
    exact h1''
  rw [h1', ← Functor.map_comp_assoc, IsIso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, reassoc_of% h2]
  erw [hb]
  rw [Functor.map_comp, Category.assoc]
  refine congrArg (fun t ↦ _ ≫ t) ?_
  have h4 : G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj L) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L) ≫
        (CategoryTheory.inv (rightDerivedPlusCompHom e)).app (DerivedCategory.Plus.Qh.obj L) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso e).hom.app L) ≫
        H.rightDerivedFunctorPlusUnit.app L := by
    rw [← cancel_mono ((rightDerivedPlusCompHom e).app (DerivedCategory.Plus.Qh.obj L)),
      Category.assoc, Category.assoc, Category.assoc, h3]
    simp [← Functor.map_comp_assoc]
  erw [reassoc_of% h4]

end

section

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The identification of the right derived functor of an exact functor with the induced functor
on derived categories, on the image of a complex. -/
theorem unit_rightDerivedPlusIsoMapDerivedCategory (K : HomotopyCategory.Plus C) :
    DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app K) ≫
        G.rightDerivedPlusIsoMapDerivedCategory.hom.app (DerivedCategory.Plus.Qh.obj K) =
      (DerivedCategory.Plus.QhCompιIsoιCompQh D).hom.app (G.mapHomotopyCategoryPlus.obj K) ≫
        G.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C).obj K) ≫
          G.mapDerivedCategory.map
            ((DerivedCategory.Plus.QhCompιIsoιCompQh C).inv.app K) := by
  have := isIso_rightDerivedFunctorPlusUnit_of_exact G
  dsimp only [rightDerivedPlusIsoMapDerivedCategory, Localization.liftNatIso_hom]
  erw [Localization.liftNatTrans_app]
  dsimp [Localization.Lifting.iso]
  simp

end

end CategoryTheory.Functor
