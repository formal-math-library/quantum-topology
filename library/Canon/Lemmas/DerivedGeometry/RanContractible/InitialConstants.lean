import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration
import Canon.Lemmas.DerivedGeometry.RanContractible.MapConstants
import Canon.Lemmas.InfinityCat.RelativeNerveConstantsInitial
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Constant maps along a family with an initial ground algebra

Along a family of algebras over a category with an initial object, at which the algebra is the
ground one, the constant maps exhaust, up to weak equivalence, the sections of the maps between
base changes.

## Main results

* `DerivedGeometry.RanContractible.isWeakEquivalence_constantsOver_mapConstants_of_isInitial`
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k] (V W : SemifreeModule (groundAlgebra k).obj)
  {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ CommDGAlgCat.{u} k)

/-- Pushing maps along an isomorphism of algebras is a bijection. -/
theorem changeMap_bijective {R R' : CommDGAlgCat.{u} k} (f : R ⟶ R') [IsIso f]
    {d : SimplexCategoryᵒᵖ} :
    Function.Bijective (changeMap (V := V) (W := W) (d := d) f) :=
  Function.bijective_iff_has_inverse.2 ⟨changeMap (inv f),
    fun g => (changeMap_comp f (inv f) g).symm.trans
      ((congrArg (fun φ => changeMap φ g) (IsIso.hom_inv_id f)).trans (changeMap_id g)),
    fun g => (changeMap_comp (inv f) f g).symm.trans
      ((congrArg (fun φ => changeMap φ g) (IsIso.inv_hom_id f)).trans (changeMap_id g))⟩

/-- **With an initial object at the ground algebra the constants are a weak equivalence.** -/
theorem isWeakEquivalence_constantsOver_mapConstants_of_isInitial {j₀ : J} (hj₀ : IsInitial j₀)
    [IsIso (fromGround (ι.obj j₀))] :
    HigherCat.IsWeakEquivalence
      (InfinityCat.RelativeNerve.constantsOver (mapConstants V W ι)) := by
  let i₀ : ULiftHom.{u + 1} J := ULiftHom.objUp j₀
  have hi₀ : IsInitial i₀ := IsInitial.ofUniqueHom (fun j => ⟨hj₀.to _⟩)
    fun j f => ULift.ext _ _ (hj₀.hom_ext _ _)
  have : IsIso ((mapConstants V W ι).app i₀) := by
    refine (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩)
    · intro g g' e
      exact ULift.ext _ _ ((changeMap_bijective V W (fromGround (ι.obj j₀))).1
        (congrArg ULift.down e))
    · intro g
      obtain ⟨g', hg'⟩ := (changeMap_bijective V W (fromGround (ι.obj j₀))).2 g.down
      exact ⟨ULift.up g', congrArg ULift.up hg'⟩
  exact InfinityCat.RelativeNerve.isWeakEquivalence_constantsOver_of_isInitial _ i₀
    (fun i => (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace) hi₀

end DerivedGeometry.RanContractible

end
