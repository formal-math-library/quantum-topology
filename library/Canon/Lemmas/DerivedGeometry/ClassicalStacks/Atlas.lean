/-
A derived scheme is classical when one atlas of it is.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.AffineOpens
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.DiscreteOpens

/-!
# Classical schemes and their atlases

A derived scheme is classical exactly when some Zariski atlas, and then every one, consists of the
spectra of discrete algebras.

## Main results

* `DerivedGeometry.Prestack.isClassical_iff_of_cover`
-/

universe u

open Simplicial SSet

namespace DerivedGeometry.Prestack

/-- **A scheme is classical exactly when the affine opens of an atlas are.**  Here `y` is any family
of affine opens of a derived stack that covers the points over fields. -/
theorem isClassical_iff_of_cover {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
    (hZ : IsDerivedStack Z.obj) {ι : Type*} {y : ι → Z.points _⦋0⦌}
    (hy : ∀ i, IsAffineOpenPoint Z (y i))
    (hc : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i) x)) :
    IsClassical Z ↔ ∀ i, animatedAlgebras.IsTruncated 0 (Z.proj.app _ (y i)) :=
  ⟨fun h i => isTruncated_of_isClassicalAmong h (hy i),
    fun ht => isUniversalMapTo_classicalPointsInclusion_of_cover hZ hy hc ht⟩

end DerivedGeometry.Prestack
