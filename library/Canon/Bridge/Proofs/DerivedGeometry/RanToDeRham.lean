import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamIdempotent
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence

/-!
# Sheaves on the de Rham prestack of a de Rham prestack

For a functor of sets `F` the natural map from the de Rham prestack of `F` to its de Rham prestack
is an isomorphism, so pullback of sheaves along it is an equivalence.  The Ran space is such a de
Rham prestack.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_underlyingPullback_toDeRham`
* `DerivedGeometry.Prestack.exists_isToDeRham_ranSpace_isEquivalence`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}

variable (F) in
/-- The natural map of the de Rham prestack of a functor of sets to its de Rham prestack is
bijective on the points over every animated algebra. -/
theorem isWeakEquivalence_fibre_toDeRham
    {η : deRhamOfFunctor.obj F ⟶ deRham (deRhamOfFunctor.obj F)} (hη : IsToDeRham η)
    (A : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map (deRhamOfFunctor.obj F).proj (SSet.const (X := Δ[0]) A)
        (deRham (deRhamOfFunctor.obj F)).proj (SSet.const A) (Hom.points η) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Hom.points_proj η).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have := isIso_toDeRham F hη
  have : IsIso (Hom.points η) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k)).map η))
  exact HigherCat.isWeakEquivalence_of_isIso _

variable [Algebra ℚ k]

/-- Pullback of sheaves along the natural map of the de Rham prestack of a functor of sets to its
de Rham prestack is an equivalence. -/
theorem isEquivalence_underlyingPullback_toDeRham
    {η : deRhamOfFunctor.obj F ⟶ deRham (deRhamOfFunctor.obj F)} (hη : IsToDeRham η) :
    InfinityCat.IsEquivalence (underlyingPullback η) :=
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  isEquivalence_underlying_pullback_of_fibrewise η (isWeakEquivalence_fibre_toDeRham F hη)

/-- **The Ran space has a natural map to its de Rham prestack along which pullback of sheaves is
an equivalence.** -/
theorem exists_isToDeRham_ranSpace_isEquivalence
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    ∃ η : ranSpace X ⟶ deRham (ranSpace X),
      IsToDeRham η ∧ IsIso η ∧ InfinityCat.IsEquivalence (underlyingPullback η) :=
  let ⟨η, hη⟩ := exists_isToDeRham (ranSpace X)
  ⟨η, hη, isIso_toDeRham _ hη, isEquivalence_underlyingPullback_toDeRham hη⟩

end DerivedGeometry.Prestack
