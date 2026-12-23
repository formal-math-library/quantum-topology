import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.Derived

/-!
# The right derived functor of an exact functor in degree zero

For an exact functor `G` the map from `(G X)[0]` to the right derived functor at `X[0]` is the
identification of `(G X)[0]` with the value at `X[0]` of the functor that `G` induces on derived
categories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
/-- On an object in degree zero, the right derived functor of an exact functor is that functor. -/
theorem toRightDerivedPlusSingle_rightDerivedPlusIsoMapDerivedCategory (X : C) :
    DerivedCategory.Plus.ι.map (G.toRightDerivedPlusSingle.app X) ≫
        G.rightDerivedPlusIsoMapDerivedCategory.hom.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj X) =
      (G.mapDerivedCategorySingleFunctor 0).inv.app X := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  let m := (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).inv.app X
  have h₁ : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
      (G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app X)) = DerivedCategory.Q.map m := by
    have : (HomotopyCategory.Plus.ι D).map (G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app X) =
        (HomotopyCategory.quotient D (.up ℤ)).map m ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K := by
      simp [Functor.mapHomotopyCategoryPlusSingleFunctorIso, K, m]
    exact (congrArg (fun t ↦ DerivedCategory.Qh.map t) this).trans
      (congrArg (fun t ↦ DerivedCategory.Qh.map t) (Category.comp_id _))
  have h₂ : G.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj K) =
      G.mapDerivedCategoryFactors.hom.app K := by
    refine (G.mapDerivedCategoryFactorsh_hom_app K).trans ?_
    refine (congrArg (· ≫ _) (G.mapDerivedCategory.map_id _)).trans ((Category.id_comp _).trans ?_)
    exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (DerivedCategory.Qh.map_id _))).trans
      (Category.comp_id _)
  have h₃ := G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app X
  have h₄ : DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj X)) ≫
      G.rightDerivedPlusIsoMapDerivedCategory.hom.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj X) =
      G.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient _ _).obj K) := by
    refine (unit_rightDerivedPlusIsoMapDerivedCategory G _).trans ((Category.id_comp _).trans ?_)
    exact (congrArg (_ ≫ ·) (G.mapDerivedCategory.map_id _)).trans (Category.comp_id _)
  rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app K)]
  refine Eq.trans ?_ h₃.symm
  refine Eq.trans ?_ h₁
  refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (DerivedCategory.Plus.ι.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₄)))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  exact (congrArg (_ ≫ ·) h₂.symm).trans (Iso.inv_hom_id_app _ _)

end CategoryTheory.Functor
