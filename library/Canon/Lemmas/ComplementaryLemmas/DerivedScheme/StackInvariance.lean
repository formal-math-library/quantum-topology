import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Prestacks equivalent to a derived stack

An equivalence of prestacks is a weak equivalence on the points of every diagram of algebras.  So
a prestack with an equivalence to a derived stack is one.

## Main results

* `ComplementaryLemmas.DerivedScheme.isDerivedStack_of_isEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : Y ⟶ X)
  (hf : InfinityCat.IsEquivalence (Hom.points f))

include hf

/-- Descent along a map of diagrams passes to equivalent prestacks. -/
theorem isLocalAlong_of_isEquivalence {K K' : Over (animatedAlgebras k : SSet.{u + 1})} (j : K ⟶ K')
    (hX : IsLocalAlong j X.obj) : IsLocalAlong j Y.obj := by
  have hw : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r (Hom.points f) (Hom.points_proj f)) :=
    fun r => mapOver.isWeakEquivalence_postcomp_of_fibrewise r Y.property X.property _
      (Hom.points_proj f) fun s => isWeakEquivalence_fibre_of_isEquivalence f hf (r.app _ s)
  have : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      KanComplex (mapOver r Y.proj) := fun r => Y.property.kanComplex_mapOver r
  have : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      KanComplex (mapOver r X.proj) := fun r => X.property.kanComplex_mapOver r
  have h := (isLocalAlong_iff_isEquivalence_precomp _ _).1 hX
  rw [isEquivalence_iff_isWeakEquivalence] at h
  refine (isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((isEquivalence_iff_isWeakEquivalence _).2
      (HigherCat.IsWeakEquivalence.of_comp_right (hw _) ?_))
  rw [← mapOver.postcomp_precomp]
  exact (hw _).comp h

/-- **A prestack with an equivalence to a derived stack** is a derived stack. -/
theorem isDerivedStack_of_isEquivalence (hX : IsDerivedStack X.obj) : IsDerivedStack Y.obj :=
  ⟨Y.property, fun n F hF => isLocalAlong_of_isEquivalence f hf _ (hX.2.1 n F hF),
    fun A B e he he' T hT => isLocalAlong_of_isEquivalence f hf _ (hX.2.2 A B e he he' T hT)⟩

end ComplementaryLemmas.DerivedScheme

end
