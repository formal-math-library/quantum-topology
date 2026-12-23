import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable

/-!
# Perfect Artin stacks

An Artin stack is perfect when its infinity-category of quasi-coherent sheaves is compactly
generated and the compact and the dualisable sheaves are the same.

## Main definitions

* `DerivedGeometry.Prestack.IsPerfectArtinStack Y`: `Y` is a perfect Artin stack.
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An Artin stack is *perfect* if its quasi-coherent sheaves form a compactly generated
infinity-category in which an object is compact exactly when it is dualisable. This holds exactly
when its diagonal is affine and its quasi-coherent sheaves are the Ind-completion of the perfect
complexes, the source's definition of perfect stacks, both for sheaves over simplicial algebras
(`DerivedGeometry.Prestack.isPerfectArtinStack_iff_isPerfectQC`) and for those over dg algebras
(`FurtherTheory.PerfectArtinStack.isPerfectArtinStack_iff_exists`).

See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: small means u-small and compact means ℵ₀-compact; perfection is taken in the form of the criterion by compact and dualisable objects, for Artin stacks. -/
def IsPerfectArtinStack (Y : Prestack k) : Prop :=
  IsArtinStack Y ∧ InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}) ∧
    ∀ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ InfinityCat.IsDualisable (qcohProj Y) x

end DerivedGeometry.Prestack
