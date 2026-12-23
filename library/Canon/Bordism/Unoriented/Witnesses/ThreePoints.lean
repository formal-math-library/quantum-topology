/-
Three points and two diffeomorphisms of them that do not commute, without orientations.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Interval

/-!
# Three points, without orientations

The disjoint union of three points has six diffeomorphisms, the permutations of the points.  The
exchange of the first two points and the exchange of the last two do not commute: the two
composites send the first point to different points.  In the unoriented bordism category they
give two automorphisms of three points which do not commute, so that they tell the composite
`f ≫ g` from the composite in the other order.  These are the unoriented twins of the witnesses
of `Canon.Bordism.Witnesses.ThreePoints`.

## Main definitions

* `Unoriented.BordismB.threePoints`: three points.
* `Unoriented.BordismB.swapFirst`: the exchange of the first two points.
* `Unoriented.BordismB.swapLast`: the exchange of the last two points.

## Main results

* `Unoriented.BordismB.swapFirst_trans_swapLast_apply`,
  `Unoriented.BordismB.swapLast_trans_swapFirst_apply`: the first exchange followed by the second
  sends the first point to the third, and the second followed by the first sends it to the
  second.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedManifold

/-- Three points: the disjoint union `(point ⊔ point) ⊔ point`. -/
def threePoints : ClosedManifold 0 :=
  (point.sum point).sum point

/-- The exchange of the first two of three points. -/
def swapFirst : threePoints.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ threePoints.carrier :=
  sumCongr (sumComm point point) (Diffeomorph.refl (𝓡 0) point.carrier ∞)

/-- The exchange of the last two of three points. -/
def swapLast : threePoints.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ threePoints.carrier :=
  (sumAssoc point point point).trans
    ((sumCongr (Diffeomorph.refl (𝓡 0) point.carrier ∞) (sumComm point point)).trans
      (sumAssoc point point point).symm)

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

end

end Unoriented
