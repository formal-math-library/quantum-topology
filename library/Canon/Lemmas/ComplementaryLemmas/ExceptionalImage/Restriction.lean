import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.ClosedEmbedding

/-!
# The exceptional inverse image on open and closed subspaces

The exceptional inverse image along `f` restricts, on a subspace that is open and closed, to the
exceptional inverse image along the restriction of `f`.

## Main results

* `ComplementaryLemmas.exceptionalInverseImageRestrict`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}} {i : Z ⟶ X} (hi : IsClosedEmbedding i)
  {f : X ⟶ Y} [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Z.Sheaf (ModuleCat.{u} R))] (E : ExceptionalInverseImage R f)

/-- The comparison of the direct image with proper supports along `f ∘ i` with the derived direct
image with proper supports along `f` of the direct image along `i`. -/
def restrictComparison [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)] :
    (properPushforwardModule R (i ≫ f)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ (pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex (pushforwardProperIso hi f).inv
      (ComplexShape.up ℤ)) DerivedCategory.Q ≫
    Functor.whiskerLeft ((pushforward (ModuleCat.{u} R) i).mapHomologicalComplex
      (ComplexShape.up ℤ)) E.α ≫
    Functor.whiskerRight (pushforward (ModuleCat.{u} R) i).mapDerivedCategoryFactors.inv
      E.lowerShriek

/-- The comparison is invertible on K-injective complexes. -/
theorem isIso_restrictComparison_app [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)]
    (K : CochainComplex (Z.Sheaf (ModuleCat.{u} R)) ℤ) [K.IsKInjective] :
    IsIso ((restrictComparison hi E).app K) := by
  have := E.isRightDerivedFunctor
  have := (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).isKInjective_mapHomologicalComplex_obj
    K
  have h₁ := isIso_rightDerived_app_of_isKInjective E.α
    (((pushforward (ModuleCat.{u} R) i).mapHomologicalComplex _).obj K)
  have h₂ : IsIso ((NatTrans.mapHomologicalComplex (pushforwardProperIso hi f).inv
      (ComplexShape.up ℤ)).app K) :=
    inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex (pushforwardProperIso hi f).symm
      (ComplexShape.up ℤ)).hom.app K))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso (DerivedCategory.Q.map _)))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (inferInstanceAs (IsIso (E.lowerShriek.map _))))

/-- The derived direct image with proper supports along `f ∘ i` is the composite of the direct image
along the closed embedding `i` with the one along `f`. -/
theorem isRightDerivedFunctor_restrictComparison
    [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)] :
    ((pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek).IsRightDerivedFunctor
      (restrictComparison hi E) (HomologicalComplex.quasiIso _ _) := by
  obtain ⟨ρ, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (Z.Sheaf (ModuleCat.{u} R))
  refine Functor.isRightDerivedFunctor_of_resolution η _ (fun K ↦ (h K).2.1) fun K ↦ ?_
  have := (h K).2.2.1
  exact isIso_restrictComparison_app hi E _

/-- The exceptional inverse image on a subspace that is open and closed is the restriction. -/
def exceptionalInverseImageRestrict (hi' : IsOpenEmbedding i) :
    ExceptionalInverseImage R (i ≫ f) :=
  have := pushforward_preservesFiniteColimits (R := R) hi
  { lowerShriek := (pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek
    α := restrictComparison hi E
    isRightDerivedFunctor := isRightDerivedFunctor_restrictComparison hi E
    functor := E.functor ⋙ (pullback (ModuleCat.{u} R) i).mapDerivedCategory
    adj := (pushforwardPullbackAdjunction hi hi').mapDerived.comp E.adj }

end ComplementaryLemmas
