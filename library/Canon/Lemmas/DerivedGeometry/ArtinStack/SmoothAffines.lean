import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal

/-!
# The affine schemes smooth over an Artin stack

Over an Artin stack with affine diagonal the affines with smooth affine base changes are those whose
map to the stack is smooth as a representable map.  So the two categories of smooth affines, with
all maps and with the smooth maps, are those over which the sheaves on an Artin stack are limits.

## Main results

* `DerivedGeometry.Prestack.IsArtinStack.smoothAffines_eq`: all maps.
* `DerivedGeometry.Prestack.IsArtinStack.smoothAffinesSmoothMaps_eq`: the smooth maps.
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry.Prestack.IsArtinStack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **The affines smooth over an Artin stack** form the full subcategory of the affine schemes over
it on those whose map to the stack is smooth as a representable map. -/
theorem smoothAffines_eq (h : IsArtinStack Y) :
    smoothAffines Y = (InfinityCat.fullSubcomplex Y.points {y | IsSmoothOver Y y}).op :=
  congrArg (fun P => (InfinityCat.fullSubcomplex Y.points P).op)
    (Set.ext fun _ => h.isSmoothOver_iff.symm)

/-- **With the smooth maps between them** they form the subcategory of the affine schemes over the
stack on the smooth ones and the smooth maps. -/
theorem smoothAffinesSmoothMaps_eq (h : IsArtinStack Y) :
    smoothAffinesSmoothMaps Y = (InfinityCat.edgeSubcomplex Y.points {e |
      IsSmoothOver Y (Y.points.δ 1 e) ∧ IsSmoothOver Y (Y.points.δ 0 e) ∧
        animatedAlgebras.IsSmooth (Y.proj.app _ e)}).op :=
  congrArg (fun P => (InfinityCat.edgeSubcomplex Y.points P).op)
    (Set.ext fun _ => and_congr h.isSmoothOver_iff.symm
      (and_congr h.isSmoothOver_iff.symm Iff.rfl))

end DerivedGeometry.Prestack.IsArtinStack
