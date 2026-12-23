import Canon.Lemmas.ComplementaryLemmas.EtalePush.Correspondence
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Right derived functors before an exact functor

## Main definitions

* `ComplementaryLemmas.rightDerivedPostcompIso`: `G (R^n F X) ≅ R^n (F ⋙ G) X` for an exact functor `G`.
* `ComplementaryLemmas.higherDirectImageThenPushIso`: `i_* R^n a_* ≅ R^n (i ∘ a)_*` for a finite morphism
  `i`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

section Derived

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- An exact functor commutes with homology. -/
def homologyPostcompIso (n : ℕ) :
    HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) n ⋙ G ≅
      G.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor C _ n :=
  Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) n)
    (ShortComplex.homologyFunctorIso G).symm

/-- An exact functor commutes with homology on the homotopy category. -/
def homotopyHomologyPostcompIso (n : ℕ) :
    HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) n ⋙ G ≅
      G.mapHomotopyCategory (ComplexShape.up ℕ) ⋙ HomotopyCategory.homologyFunctor C _ n :=
  Quotient.natIsoLift _ (Functor.isoWhiskerRight
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℕ) n) G ≪≫
    homologyPostcompIso G n ≪≫ Functor.isoWhiskerLeft (G.mapHomologicalComplex _)
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℕ) n).symm ≪≫
    Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors _).symm
      (HomotopyCategory.homologyFunctor C _ n))

/-- `G (R^n F X) ≅ R^n (F ⋙ G) X` for an exact functor `G`. -/
def rightDerivedPostcompIso [HasInjectiveResolutions A] (n : ℕ) :
    F.rightDerived n ⋙ G ≅ (F ⋙ G).rightDerived n :=
  Functor.isoWhiskerLeft F.rightDerivedToHomotopyCategory (homotopyHomologyPostcompIso G n) ≪≫
    Functor.isoWhiskerLeft (injectiveResolutions A)
      (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) _)
        (HomotopyCategory.homologyFunctor C _ n))

end Derived

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X S T : Scheme.{u}}

/-- `i_* R^n a_* ≅ R^n c_*` for a finite morphism `i` and `c = i ∘ a`. -/
def higherDirectImageThenPushIso (a : X ⟶ S) (i : S ⟶ T) (c : X ⟶ T) (h : a ≫ i = c) [IsFinite i]
    (n : ℕ) : a.etaleHigherDirectImage n ⋙ etalePush i ≅ c.etaleHigherDirectImage n :=
  Functor.isoWhiskerRight (etalePushDerivedIso a n).symm (etalePush i) ≪≫
    rightDerivedPostcompIso (etalePush a) (etalePush i) n ≪≫
    rightDerivedMapIso (etalePushComp a i c h) n ≪≫ etalePushDerivedIso c n

end ComplementaryLemmas
