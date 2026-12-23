import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.InfinityCat.Rigid
import Canon.Lemmas.InfinityCat.Proofs.PointAdjunction
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.InfinityCat.Transport.UliftStable
import Canon.Lemmas.InfinityCat.UnitConstraintExistence

/-!
# Spectra act on compactly generated symmetric monoidal infinity-categories

In every universe that holds the small simplicial sets as small ones, the lift of spectra acts on
a presentably stable symmetric monoidal infinity-category by a stable tensor product with the
sphere as unit, and if the category is compactly generated the point at each compact object has a
right adjoint that preserves small colimits.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.1 and Proposition 7.3.2.

## Main results

* `InfinityCat.exists_pointData`: the action and the points, given that spectra are stable and the
  sphere is compact.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

open SymmetricMonoidalInfinityCategory
open InfinityFoundations (spectra omegaInfinity)

/-- **The lift of spectra, the sphere and the points of compact objects.** -/
theorem exists_pointData (hst : IsStableCategory spectra.{w})
    (hS : ∀ L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}, IsLeftAdjoint L omegaInfinity.{w} →
      SSet.IsCardinalCompact.{w} ℵ₀ (L.app (op ⦋0⦌) kanComplexNerve.point.{w}))
    (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{max u (w + 1)})) :
    ∃ (U : SSet.QCat.{max u (w + 1)}) (S : U.obj _⦋0⦌)
      (a : TwoCells.timesQCat U (underlyingQCat A) ⟶ underlyingQCat A),
      IsStableTensorProduct.{w} (C := U.obj) (D := (underlyingQCat A).obj) a.hom ∧
      AreNaturallyEquivalent (lift (SSet.const S) (𝟙 (underlyingQCat A).obj) ≫ a.hom)
        (𝟙 (underlyingQCat A).obj) ∧
      ∀ c : (underlyingQCat A).obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
        ∃ (F : U ⟶ underlyingQCat A) (G : underlyingQCat A ⟶ U),
          Nonempty (Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
          SSet.PreservesSmallColimits.{w} G.hom ∧
          ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e := by
  obtain ⟨_, hp⟩ := InfinityFoundations.exists_isPresentable_spectra.{w}
  obtain ⟨L, hL⟩ := InfinityFoundations.exists_isLeftAdjoint_omegaInfinity.{w}
  let U : SSet.QCat.{max u (w + 1)} :=
    ⟨SSet.uliftFunctor.{u, w + 1}.obj spectra.{w}, inferInstance⟩
  let S : U.obj _⦋0⦌ := ULift.up (L.app (op ⦋0⦌) kanComplexNerve.point.{w})
  have hev : ∀ (E : SSet.{max u (w + 1)}) (_ : E.Quasicategory), IsPresentable.{w} E →
      SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U.obj E).ι ≫ SSet.evalAt E S) :=
    fun E _ hE hEs => InfinityFoundations.isEquivalence_evalAt_uliftSpectra hL E hE hEs
  obtain ⟨_, hAp⟩ := hA.1.1
  have : (underlyingQCat A).obj.Quasicategory := (underlyingQCat A).property
  obtain ⟨a, η, ha, hη⟩ := exists_isUnitConstraint (U := U.obj) hAp (hev _ inferInstance hAp hA.2)
  refine ⟨U, S, ObjectProperty.homMk a, isStableTensorProduct_of_unit ha ⟨η, hη⟩ hAp hA.2 hev,
    ⟨η, hη⟩, fun c hc => ?_⟩
  exact exists_point_adjunction (A := underlyingQCat A) (isPresentable_ulift_iff.{w, u, w + 1}.2 hp)
    (isStableCategory_ulift hst) ((isCardinalCompact_ulift_iff.{w, u, w + 1} ℵ₀ _).2 (hS L hL)) hev
    hAp hA.2 hgen hc

end InfinityCat
