import Canon.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.FurtherTheorems.TangleHypothesis

/-!
# The two values of a functor out of the delooped tangles

The framed `k`-dimensional tangles in `ℝ^m × ℝ^k`, delooped `m` times, form an
`(∞, m + k)`-category with a distinguished object, the empty tangle, and the point `{0}` of `ℝ^m` is
an `m`-fold endomorphism of it.  So a functor from it to an `(∞, m + k)`-category `C` has two values
of interest: an object of `C` and an `m`-fold endomorphism of this object.  This file defines the
space of such pairs and the map that sends a functor to its pair.

## Main definitions

* `FurtherTheorems.TangleHypothesis.pairSpace m k C`: the pairs of an object of `C` and an `m`-fold
  endomorphism of it.
* `FurtherTheorems.TangleHypothesis.evPair m k C`: evaluation of functors at the distinguished object
  and at the point.
-/

universe u

open CategoryTheory CartesianMonoidalCategory HigherBord HigherCat HigherTangle

namespace FurtherTheorems.TangleHypothesis

/-- The functor that an object of the category of functors is: its restriction to the unique cell of
the walking object. -/
def functorCategory.toMap {n : ℕ} (A C : NUpleSimplicialSpace.{u} n) :
    (functorCategory A C).core ⟶ coherentNat A C :=
  coherentNat.precomp (lift (𝟙 A)
    { app := fun l => SSet.const (ULift.up (Quot.mk _ (toZero l.unop)))
      naturality := fun l l' f => by
        ext q x
        exact congrArg ULift.up (congrArg (Quot.mk _) (funext fun i => Subsingleton.elim _ _)) }) C

variable (m k : ℕ)

/-- The boundary of the `m`-cell, mapped to the families of intervals: the faces of the framed point
`{0}` of `ℝ^m` are empty tangles, and these are their intervals. -/
noncomputable def boundaryIntervals :
    representableBoundary.{0} (cellIndex (m + k) m) ⟶ IntN (m + k) :=
  representableBoundaryι _ ≫ representable.desc (Tang.pointIntervals m k)

/-- The space of the pairs `(1, η)` of an object `1` of an `(∞, m + k)`-category `C` and an object
`η` of `Ω^m C`, that is, an `m`-fold endomorphism `η` of `1`.  A vertex of it consists of
* an `m`-morphism `η` of `C`, as a coherent map from the `m`-cell to `C`,
* an object `1` of `C`, as a coherent map from the families of intervals `IntN (m + k)` to `C`: the
  levels of `IntN (m + k)` are contractible, and for every `C` evaluation at any family of intervals
  is a weak homotopy equivalence from these maps to the objects of `C`,
* a path from the boundary of `η` to the boundary all of whose cells are the object `1`.

So the pairs with a given object `x` are the space `HigherCat.kEnd m C x` of the `m`-fold
endomorphisms of `x`.  For `m = 0` the boundary is empty, and `η` is any object of `C`.  The levels
of an `(∞, m + k)`-category are Kan complexes, so that equivalent ones have equivalent spaces of
pairs.

The levels of an `(∞, m + k)`-category `C` are Kan complexes, so that the space is a homotopy
pullback.  It is equivalent to the one in which `1` is an object of `C` itself.

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: an object of C is given as a coherent map to C from IntN, the base of the tangles: the levels of IntN are contractible, so that these maps are equivalent to the objects of C; C is any (m+k)-uple simplicial space, the source's being the complete (m+k)-fold Segal spaces, with Kan complexes as levels. -/
noncomputable abbrev pairSpace (C : NUpleSimplicialSpace.{0} (m + k)) : SSet.{0} :=
  hoPullback (coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C)
    (coherentNat.precomp (boundaryIntervals m k) C)

/-- The pair `(1, η)` of a functor `Z` from the `m`-fold delooping of the framed `k`-dimensional
tangles in `ℝ^m × ℝ^k` to `C`.  The object `1` is the value of `Z` at the distinguished object, its
restriction to the empty tangles.  The endomorphism `η` of `1` is the value of `Ω^m Z` at the point
`{0}` of `ℝ^m` with its standard framing.  The boundary of this point is empty, so that the boundary
of `η` is constant at `1`.

The map goes from the space of objects of the `(∞, m + k)`-category of functors to the space of
pairs.

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: m = n - k; the delooping is the (m+k)-uple simplicial space Tang 0 m k, not completed; C is any (m+k)-uple simplicial space; this is the map Z ↦ (1, η) alone, that it is an equivalence for C with adjoints is a theorem. -/
noncomputable def evPair (C : NUpleSimplicialSpace.{0} (m + k)) :
    (functorCategory (Tang 0 m k) C).core ⟶ pairSpace m k C :=
  functorCategory.toMap _ C ≫ hoPullback.lift
    (a := coherentNat.precomp (representable.desc (Tang.point 0 m k)) C)
    (b := coherentNat.precomp (Tang.empty 0 m k) C)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, Tang.cellBoundary_point]; rfl)

end FurtherTheorems.TangleHypothesis
