import Canon.Bridge.Proofs.Export.Higher.MatchingWeighted
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Export.Higher.IsStringDiagramSegal.Statements
import Canon.Lemmas.Export.Higher.StringDiagramSpace
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Fibrant replacements of spaces of strings are Segal in both upper directions

The space of strings is a Segal space in the direction of strings and in that of chains, and a
levelwise weak equivalence into a fibrant object keeps this.  The matching maps of the slices of a
fibrant object are Kan fibrations.

## Main results

* `Export.isStringDiagram_isSegalAlong_level_proved`
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace Export

/-- A diagram fibrant for the injective model structure extends maps along levelwise acyclic
monomorphisms. -/
theorem isInjectivelyFibrant_of_injectiveFibrations {J : Type} [SmallCategory J]
    {X : J ⥤ SSet.{u}} (hX : SimplicialPresheaf.injectiveFibrations J (terminal.from X)) :
    Canon.IsInjectivelyFibrant X := fun A B i hi hw v ↦ by
  have : HasLiftingProperty i (terminal.from X) := hX i ⟨fun _ ↦ inferInstance, fun j ↦
    (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hw j))⟩
  have sq : CommSq v i (terminal.from X) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- An injectively fibrant triple simplicial space receiving a levelwise weak equivalence from
a space of strings satisfies the Segal condition along its second and along its third direction.

Route: the space of strings is a Segal space in the direction of strings by
`Export.StringDiagram.isSegalSpace_slice_one`; a levelwise weak equivalence of levelwise Kan
complexes keeps this by `HigherCat.isSegalSpace_iff_of_isWeakEquivalence`; the matching maps of the
fibrant object are fibrations by `Export.MatchingWeighted.isReedyFibrantFor_slice`.  The direction
of chains, by `Export.StringDiagram.isSegalSpace_slice_two`, is a departure that adds a clause. -/
theorem isStringDiagram_isSegalAlong_level_proved (P : StringDiagram.{u})
    (X : HigherCat.NUpleSimplicialSpace.{u} 3)
    (hX : SimplicialPresheaf.injectiveFibrations _ (terminal.from X)) (η : P.space ⟶ X)
    (hη : ∀ k, HigherCat.IsWeakEquivalence (η.app k)) :
    IsSegalAlong {1, 2} X := by
  intro i hi k
  have hf := isInjectivelyFibrant_of_injectiveFibrations hX
  refine ⟨MatchingWeighted.isReedyFibrantFor_slice hf i k, ?_⟩
  have hs : HigherCat.IsSegalSpace (P.space.slice i k) := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := hi
    exacts [P.isSegalSpace_slice_one k, P.isSegalSpace_slice_two k]
  exact (HigherCat.isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (HigherCat.sliceFunctor i k).op η) (fun _ ↦ hη _) hs.1
    fun _ ↦ hf.kanComplex_obj _).1 hs

end Export
