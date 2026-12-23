/-
Three points and two diffeomorphisms of them that do not commute.
-/
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.CollarReparam

/-!
# Three points

The disjoint union of three positive points has six orientation-preserving diffeomorphisms, the
permutations of the points.  The exchange of the first two points and the exchange of the last
two do not commute: the two composites send the first point to different points.  In the bordism
category they give two automorphisms of three points which do not commute, so that they tell the
composite `f ≫ g` from the composite in the other order.

## Main definitions

* `BordismB.threePoints`: three positive points.
* `BordismB.swapFirst`: the exchange of the first two points.
* `BordismB.swapLast`: the exchange of the last two points.

## Main results

* `BordismB.swapFirst_trans_swapLast_apply`, `BordismB.swapLast_trans_swapFirst_apply`: the first
  exchange followed by the second sends the first point to the third, and the second followed by
  the first sends it to the second.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- Three positive points: the disjoint union `(point ⊔ point) ⊔ point`. -/
def threePoints : ClosedOrientedManifold 0 :=
  (point.sum point).sum point

/-- The exchange of the first two of three points. -/
def swapFirst : threePoints.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ threePoints.carrier :=
  sumCongr (sumComm point point) (Diffeomorph.refl (𝓡 0) point.carrier ∞)

/-- The exchange of the last two of three points. -/
def swapLast : threePoints.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ threePoints.carrier :=
  (sumAssoc point point point).trans
    ((sumCongr (Diffeomorph.refl (𝓡 0) point.carrier ∞) (sumComm point point)).trans
      (sumAssoc point point point).symm)

/-- The exchange of the first two points preserves orientation. -/
theorem preserves_swapFirst : threePoints.orientation.Preserves threePoints.orientation swapFirst :=
  preserves_sumCongr (preserves_sumComm point point) (Manifold.Orientation.Preserves.id _)

/-- The exchange of the last two points preserves orientation. -/
theorem preserves_swapLast : threePoints.orientation.Preserves threePoints.orientation swapLast :=
  preserves_trans (preserves_sumAssoc point point point)
    (preserves_trans
      (preserves_sumCongr (Manifold.Orientation.Preserves.id _) (preserves_sumComm point point))
      (preserves_sumAssoc_symm point point point))

/-- The exchange of the first two points followed by the exchange of the last two preserves
orientation. -/
theorem preserves_swapFirst_trans_swapLast :
    threePoints.orientation.Preserves threePoints.orientation (swapFirst.trans swapLast) :=
  preserves_trans preserves_swapFirst preserves_swapLast

/-- The exchange of the last two points followed by the exchange of the first two preserves
orientation. -/
theorem preserves_swapLast_trans_swapFirst :
    threePoints.orientation.Preserves threePoints.orientation (swapLast.trans swapFirst) :=
  preserves_trans preserves_swapLast preserves_swapFirst

/-- The exchange of the first two points followed by the exchange of the last two sends the
first point to the third. -/
theorem swapFirst_trans_swapLast_apply (x : point.carrier) :
    (swapFirst.trans swapLast) (Sum.inl (Sum.inl x)) = Sum.inr x :=
  rfl

/-- The exchange of the last two points followed by the exchange of the first two sends the
first point to the second. -/
theorem swapLast_trans_swapFirst_apply (x : point.carrier) :
    (swapLast.trans swapFirst) (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr x) :=
  rfl

end BordismB
