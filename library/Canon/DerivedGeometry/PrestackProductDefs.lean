import Canon.DerivedGeometry.Prestack

/-!
# The product of two prestacks

The product is the strict fibre product of the two left fibrations over animated algebras; its
projections and the maps into it are in `Canon.DerivedGeometry.PrestackProduct`.

## Main definitions

* `DerivedGeometry.Prestack.prod X Y`: the product.
-/

universe u

open CategoryTheory Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The *product* of two prestacks: over an animated algebra its points are the pairs of a point
of `X` and a point of `Y`.

See more: standard textbooks
Convention: products of functors to spaces are the strict fibre products of their left fibrations, lying over animated algebras through the second factor, whose algebra is that of the first. -/
noncomputable def prod (X Y : Prestack k) : Prestack k :=
  ⟨Over.mk (pullback.snd X.proj Y.proj ≫ Y.proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) X.proj Y.proj X.property)
      Y.property⟩

end DerivedGeometry.Prestack
