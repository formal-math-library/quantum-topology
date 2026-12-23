import Canon.Braid.Pure
import Canon.ChordDiagram.OfSingularBraid
import Canon.RingTheory.GradedCompletion

/-!
# Universal Vassiliev invariants of pure braids

A map from the pure braid group on `m` strands to the completed algebra of horizontal chord
diagrams on `m` strands is a universal Vassiliev invariant when its linear extension takes every
singular pure braid with `n` double points to the chord diagram of that singular braid plus
terms of degree greater than `n`.

## Main definitions

* `Braid.IsUniversalVassiliev Z`: the map `Z` on pure braids is a universal Vassiliev invariant.
-/

namespace Braid

open ChordDiagram

/-- A map `Z` from the pure braid group on `m` strands to the graded completion of the algebra
of horizontal chord diagrams on `m` strands is a universal Vassiliev invariant of pure braids
when its linear extension takes every singular pure braid with `n` double points to the chord
diagram of that singular braid plus terms of degree greater than `n`. A singular braid `s` with
trivial permutation is read in the group algebra of the pure braid group as the element `x`
that its desingularization determines; the condition on `s` is that the value of the linear
extension of `Z` at `x` has no term of degree less than the number of double points of `s`, and
that its term of that degree is the chord diagram of `s`.

See more: standard textbooks
Convention: coefficients lie in any commutative ring `k` (the sources take the rationals); the singular braids are those with trivial permutation, each read as the element of the group algebra of pure braids whose image in the group algebra of all braids is its desingularization. -/
def IsUniversalVassiliev {k : Type*} [CommRing k] {m : ℕ}
    (Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)) : Prop :=
  ∀ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 →
    ∃ x : MonoidAlgebra k ↥(PureBraidGroup m),
      MonoidAlgebra.mapDomain Subtype.val x = SingularBraidMonoid.desingularize k m s ∧
      (∀ d < s.doublePoints,
        GradedCompletion.component (HorizontalAlgebra.gradedPart k m) d
          (Finsupp.linearCombination k Z x.coeff) = 0) ∧
      GradedCompletion.component (HorizontalAlgebra.gradedPart k m) s.doublePoints
          (Finsupp.linearCombination k Z x.coeff) =
        SingularBraidMonoid.chordDiagram k m s

end Braid
