import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsReflection
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion

/-!
# Transport to the affine points is seen on one point

In a family over schemes and pointed finite sets whose simplices over each scheme form a symmetric
monoidal infinity-category, the coCartesian sections over the affine points of a scheme form one
too, and transport from the scheme to its affine points is a symmetric monoidal functor between
them.  So it is an equivalence as soon as it is one on the fibres over one point.

## Main results

* `DerivedGeometry.isEquivalence_toPointsSections_of_underlying`: the reduction to one point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}

/-- The family over schemes and pointed finite sets, as a coCartesian family. -/
theorem isCoCartesianFamily_snd_operatorPair (hq : IsCoCartesianFibration q)
    (hsm : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X)) :
    IsCoCartesianFamily (pullback.snd q (operatorPair (qcsSchemes k))) := by
  have sq := IsPullback.of_hasPullback q (operatorPair (qcsSchemes k))
  refine ⟨hq.of_isPullback sq, fun s => ?_⟩
  obtain ⟨⟨X⟩, rfl⟩ := nerveEquiv.symm.surjective s
  have h₁ := (isPullback_familyFibre (pullback.snd q (operatorPair (qcsSchemes k)))
    (nerveEquiv.symm (op X))).paste_horiz sq
  have h₂ := Scheme.isPullback_schemeFibreProj q X
  refine IsSymmetricMonoidal.of_isPullback_id (t := (h₁.isoIsPullback _ _ h₂).hom) ?_ (hsm X)
  exact IsPullback.of_horiz_isIso
    ⟨(IsPullback.isoIsPullback_hom_snd _ _ h₁ h₂).trans (Category.comp_id _).symm⟩

/-- The coCartesian sections over the affine points of a scheme form a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal_pointsSections (hq : IsCoCartesianFibration q)
    (hsm : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X))
    (X : (qcsSchemes k).FullSubcategory) :
    IsSymmetricMonoidal (coCartesianSectionsProj q (pointsBase X)) := by
  have sq := IsPullback.of_hasPullback q (operatorPair (qcsSchemes k))
  obtain ⟨ψ, hψ, hψι⟩ : ∃ ψ : (coCartesianSections (pullback.snd q (operatorPair (qcsSchemes k)))
      (nerveMap (pointsToAffines X) ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        coCartesianSections q (pointsBase X), IsIso ψ ∧
      ψ ≫ (coCartesianSections q (pointsBase X)).ι = (coCartesianSections _ _).ι ≫
        (ihom (nerve (AffinePoints X))).map (pullback.fst _ _) ▷ NFin.{u + 1} :=
    exists_isIso_coCartesianSections_of_isPullback sq hq
      (nerveMap (pointsToAffines X) ▷ NFin.{u + 1})
  have h := (isCoCartesianFamily_snd_operatorPair hq hsm).isSymmetricMonoidal_sections
    (nerveMap (pointsToAffines X))
  refine IsSymmetricMonoidal.of_isPullback_id (t := inv ψ) ?_ h
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.comp_id, IsIso.inv_comp_eq]
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (whiskerRight_snd _ _)))).symm.trans
      ((congrArg (· ≫ snd _ _) hψι.symm).trans (Category.assoc _ _ _))

/-- A scheme has an affine point. -/
theorem nonempty_affinePoints (X : (qcsSchemes k).FullSubcategory) :
    Nonempty (AffinePoints X) :=
  have : IsEmpty (Spec (CommRingCat.of PUnit.{u + 1})) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))
  ⟨(exists_affinePointHom_eq (X := X) (CommRingCat.of PUnit.{u + 1})
    (isInitialOfIsEmpty.to _)).choose⟩

/-- A map to the sections over the points that comes from the cone of the points lies over the
pointed finite sets. -/
theorem toPointsSections_comp_proj {X : (qcsSchemes k).FullSubcategory}
    {G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase X) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hG : familyOf G = ι₁ ≫ h)
    (hh : h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X) :
    G ≫ coCartesianSectionsProj q (pointsBase X) = Scheme.schemeFibreProj q X := by
  obtain ⟨y⟩ := nonempty_affinePoints X
  have e₁ : familyOf G ≫ q =
      _ ◁ (G ≫ coCartesianSectionsProj q (pointsBase X)) ≫ pointsBase X := by
    rw [familyOf, uncurry_eq_familiesMap, Category.assoc, familiesMap_comp, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  have e₂ : familyOf G ≫ q = _ ◁ Scheme.schemeFibreProj q X ≫ pointsBase X := by
    rw [hG, Category.assoc, hh, ι₁_comp_assoc, ι₁_pointsHomotopy]
  have hp : pointsBase X ≫ Scheme.operatorBase.toFinPointed = snd _ _ := rfl
  have e := congrArg (· ≫ Scheme.operatorBase.toFinPointed) (e₁.symm.trans e₂)
  simp only [Category.assoc, hp, whiskerLeft_snd] at e
  have e' := congrArg (lift (SSet.const (nerveEquiv.symm y)) (𝟙 _) ≫ ·) e
  simpa only [lift_snd_assoc, Category.id_comp] using e'

/-- **Transport to the affine points is an equivalence if it is one over one point.** -/
theorem isEquivalence_toPointsSections_of_underlying (hq : IsCoCartesianFibration q)
    (hsm : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X))
    {X : (qcsSchemes k).FullSubcategory}
    {G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase X) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hG : familyOf G = ι₁ ≫ h)
    (hh₀ : ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι)
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (hGp : G ≫ coCartesianSectionsProj q (pointsBase X) = Scheme.schemeFibreProj q X)
    (h₁ : InfinityCat.IsEquivalence (fibreMap G hGp (NFin.pt.{u + 1} 1))) :
    InfinityCat.IsEquivalence G := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have sq := Scheme.isPullback_schemeFibreProj q X
  have hs : IsSymMonFunctor (Scheme.schemeFibreProj q X)
      (coCartesianSectionsProj q (pointsBase X)) G :=
    ⟨hGp, fun e he => isCoCartesianEdge_toSections hq hG hh₀ hhe e
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he)⟩
  exact hs.isEquivalence_of_underlying (hsm X) (isSymmetricMonoidal_pointsSections hq hsm X) h₁

end DerivedGeometry
