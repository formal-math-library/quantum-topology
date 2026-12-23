import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesExtension

/-!
# Naturality of currying, and locality

The comparison of pairs with triples is natural in the left fibration.  Hence a map `W` over the
base is local for the product of a map of left fibrations with `Z` exactly when its simplicial set
of maps out of `Z` is local for the map itself: this is how descent passes to mapping prestacks.

## Main results

* `SSet.ArrowRetraction.constTriple_naturality`
* `SSet.ArrowRetraction.isWeakEquivalence_precomp_arrowTriplesMap_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

variable {B T T' W Z : SSet.{u}}

/-- The product of a map over the base with `Z`. -/
abbrev pairsMap (e : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (he : e ≫ q = q') (z : Z ⟶ B) :
    pullback q' z ⟶ pullback q z :=
  pullback.lift (pullback.fst q' z ≫ e) (pullback.snd q' z)
    (by rw [Category.assoc, he, pullback.condition])

/-- The product of a map over the base with `Z` lies over the base. -/
theorem pairsMap_hom (e : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (he : e ≫ q = q') (z : Z ⟶ B) :
    pairsMap e he z ≫ pullback.snd q z ≫ z = pullback.snd q' z ≫ z := by
  rw [pairsMap, pullback.lift_snd_assoc]

/-- The triple with a constant arrow is natural in the simplicial set over the base. -/
theorem constTriple_naturality (e : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (he : e ≫ q = q')
    (z : Z ⟶ B) :
    constTriple q' z ≫ arrowTriplesMap e he z = pairsMap e he z ≫ constTriple q z := by
  subst he
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap, triplesLift_point, Category.assoc]
    simp only [constTriple, triplePoint, pairsMap, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_fst]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, Category.assoc]
    simp only [constTriple, tripleArrow, pullback.lift_fst_assoc, pullback.lift_snd,
      Category.assoc, pairsMap]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_end, Category.assoc]
    simp only [constTriple, tripleEnd, pullback.lift_snd, pairsMap, Category.assoc]

/-- **Locality passes through currying.** For a map of left fibrations `e`, restriction along
the triples of `e` is a weak equivalence exactly when restriction along `e ×_B Z` is one. -/
theorem isWeakEquivalence_precomp_arrowTriplesMap_iff (e : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B}
    (he : e ≫ q = q') (hq : leftFibrations q) (hq' : leftFibrations q') (z : Z ⟶ B)
    (p : W ⟶ B) :
    HigherCat.IsWeakEquivalence
        (InfinityCat.mapOver.precomp (arrowTriplesMap e he z) (arrowTriplesMap_hom e he z) p) ↔
      HigherCat.IsWeakEquivalence
        (InfinityCat.mapOver.precomp (pairsMap e he z) (pairsMap_hom e he z) p) := by
  have key : InfinityCat.mapOver.precomp (arrowTriplesMap e he z) (arrowTriplesMap_hom e he z) p ≫
      InfinityCat.mapOver.precomp (constTriple q' z) (constTriple_hom q' z) p =
      InfinityCat.mapOver.precomp (constTriple q z) (constTriple_hom q z) p ≫
        InfinityCat.mapOver.precomp (pairsMap e he z) (pairsMap_hom e he z) p := by
    rw [precomp_comp, precomp_comp]
    congr 1
    exact constTriple_naturality e he z
  have h := isWeakEquivalence_precomp_constTriple q hq z p
  have h' := isWeakEquivalence_precomp_constTriple q' hq' z p
  constructor
  · intro he'
    exact h.of_comp_left (key ▸ he'.comp h')
  · intro he'
    exact h'.of_comp_right (key ▸ h.comp he')

end SSet.ArrowRetraction
