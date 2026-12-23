/-
Locally constant maps out of the disks in an interval.
-/
import Canon.FactorizationHomology.IntervalAlgebra

/-!
# Locally constant maps on the disks in an interval

The disks in an interval `J`, with their inclusions, form an ordinary coloured operad.  A map out
of it is locally constant when it inverts the inclusions that are isotopy equivalences; these are
the maps that factor through the operad in which the embeddings of disks form spaces.

## Main definitions

* `FactorizationHomology.IntervalOp.IsLocallyConstant J T`: the map `T` on the families of
  disc-like open subsets of `J` is locally constant.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FactorizationHomology.IntervalOp

/-- The map `T`, from the simplicial set of finite families of disc-like open subsets of `J` to
a simplicial set `V`, is *locally constant*: the inclusion `U ⊆ U'` of two disc-like open
subsets that is an isotopy equivalence, so that every component of `U'` contains exactly one
component of `U` and the two are of the same kind, is carried to an invertible edge of `V`.

See more: ayala-francis-factorization-homology p.14
Convention: `J` is an interval, its end points least and greatest, `V` an ∞-category, in which an invertible edge is an equivalence; off these the formula is kept, no claim made. Only local constancy is defined: that `T` is a map of coloured operads over pointed finite sets is asked where it is used. -/
def IsLocallyConstant (J : Set ℝ) {V : SSet.{u + 1}} (T : (IntervalOp.{u} J).1 ⟶ V) : Prop :=
  ∀ (U U' : Set ℝ) (h : IsIsotopyEquivalence J U U'),
    IsInvertibleEdge ((inclEdge h.isDiscLike_left h.isDiscLike_right h.subset).map T)

end FactorizationHomology.IntervalOp
