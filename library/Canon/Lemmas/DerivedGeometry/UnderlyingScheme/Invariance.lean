import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase

/-!
# Invariance of underlying schemes

## Main results

* `DerivedGeometry.IsUnderlyingScheme.comp_iso`: an isomorphic scheme underlies the same prestack.
* `DerivedGeometry.exists_isUnderlyingScheme_iff`: equivalent prestacks have the same underlying
  schemes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y : Prestack k} {X₀ Y₀ : Over (Spec (CommRingCat.of k))}
  {e' : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}

/-- An isomorphic scheme underlies the same prestack. -/
theorem IsUnderlyingScheme.comp_iso {X : Over (animatedAlgebras k)}
    {e : (classicalPoints X).left ⟶ schemePointsNerve X₀} (he : IsUnderlyingScheme X X₀ e)
    (i : X₀ ≅ Y₀) : IsUnderlyingScheme X Y₀ (e ≫ nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map i.hom))) := by
  have := he.2.2.1
  exact ⟨(Category.assoc _ _ _).trans he.1, he.2.comp (@InfinityCat.isEquivalence_of_isIso _ _ _
    (Iso.isIso_hom (elementsIso ((Scheme.schemePoints (CommRingCat.of k)).mapIso i))) _)⟩

/-- An underlying scheme passes along an equivalence over animated algebras. -/
theorem IsUnderlyingScheme.of_isEquivalenceOver {φ : X.obj ⟶ Y.obj}
    (hφ : IsEquivalenceOver X.proj Y.proj φ.left) (he' : IsUnderlyingScheme Y.obj Y₀ e') :
    IsUnderlyingScheme X.obj Y₀ (classicalPointsMap φ ≫ e') := by
  have := animatedAlgebras.quasicategory k
  have : SSet.InnerFibration X.proj := leftFibrations.innerFibration X.property
  have : SSet.InnerFibration Y.proj := leftFibrations.innerFibration Y.property
  exact ⟨by rw [Category.assoc, he'.1, classicalPointsMap_algebra],
    (hφ.isEquivalence_baseChange (isPullback_fibreProduct _ _) (isPullback_fibreProduct _ _)
      ((Subcomplex.lift_ι_assoc _ (range_classicalPointsMap_le φ) _).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans
          (Category.assoc _ _ _).symm)))
      (classicalPointsMap_algebra φ)).comp he'.2⟩

/-- **Equivalent prestacks have the same underlying schemes.** -/
theorem exists_isUnderlyingScheme_iff {φ : X ⟶ Y} (hφ : Prestack.IsPointwiseEquivalence φ) :
    (∃ e, IsUnderlyingScheme X.obj X₀ e) ↔ ∃ e, IsUnderlyingScheme Y.obj X₀ e := by
  have := animatedAlgebras.quasicategory k
  have h := isEquivalenceOver_of_isWeakEquivalence_fibres X.property Y.property φ.hom hφ
  obtain ⟨ψ, hψ⟩ := h.exists_overHom_inverse X.property Y.property
  exact ⟨fun ⟨_, he⟩ => ⟨_, he.of_isEquivalenceOver hψ⟩,
    fun ⟨_, he⟩ => ⟨_, he.of_isEquivalenceOver h⟩⟩

end DerivedGeometry

end
