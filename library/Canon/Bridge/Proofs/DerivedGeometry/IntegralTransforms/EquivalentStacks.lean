import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Prestacks equivalent to derived stacks

A prestack equivalent to a derived stack is one.

## Main results

* `DerivedGeometry.Prestack.isDerivedStack_iff_of_isEquivalenceOver`
-/

universe u

open CategoryTheory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Being a derived stack is invariant under equivalences over the base.** -/
theorem isDerivedStack_iff_of_isEquivalenceOver {Y Z : Prestack k} (e : Y.obj ⟶ Z.obj)
    (he : IsEquivalenceOver Y.obj.hom Z.obj.hom e.left) :
    IsDerivedStack Y.obj ↔ IsDerivedStack Z.obj := by
  rw [isDerivedStack_iff Y.property, isDerivedStack_iff Z.property]
  refine forall_congr' fun c => ?_
  suffices H : ∀ {T T' : Over (animatedAlgebras k : SSet.{u + 1})} (g : T ⟶ T'),
      IsLocalAlong g Y.obj ↔ IsLocalAlong g Z.obj from H _
  intro T T' g
  have hw : ∀ {T : SSet.{u + 1}} (r : T ⟶ (animatedAlgebras k : SSet.{u + 1})),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r e.left (Over.w e)) := fun {T} r =>
    mapOver.isWeakEquivalence_postcomp_of_fibrewise r Y.property Z.property e.left (Over.w e)
      fun s => he.isWeakEquivalence_onFibre (SSet.const (r.app _ s))
  have : ∀ T : SSet.{u + 1}, ∀ r : T ⟶ (animatedAlgebras k : SSet.{u + 1}),
      KanComplex (mapOver r Y.obj.hom) := fun _ r => Y.property.kanComplex_mapOver r
  have : ∀ T : SSet.{u + 1}, ∀ r : T ⟶ (animatedAlgebras k : SSet.{u + 1}),
      KanComplex (mapOver r Z.obj.hom) := fun _ r => Z.property.kanComplex_mapOver r
  rw [isLocalAlong_iff_isEquivalence_precomp, isLocalAlong_iff_isEquivalence_precomp,
    isEquivalence_iff_isWeakEquivalence, isEquivalence_iff_isWeakEquivalence]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HigherCat.IsWeakEquivalence.of_comp_left (hw T'.hom) ?_
    rw [mapOver.postcomp_precomp]
    exact h.comp (hw T.hom)
  · refine HigherCat.IsWeakEquivalence.of_comp_right (hw T.hom) ?_
    rw [← mapOver.postcomp_precomp]
    exact (hw T'.hom).comp h

end DerivedGeometry.Prestack
