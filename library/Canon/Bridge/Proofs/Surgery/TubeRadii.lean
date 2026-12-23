import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# The framed link of the radii of a tube in space

* `Knot.Tube.toSpatial`: the cores of a tube in space, in period one, framed by the radii.
* `Knot.Tube.framingNumber_toSpatial`: its framing numbers.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Knot.Tube

variable {n : ℕ}

/-- A tube in space gives a link of period one with the radii as its fields. -/
def toSpatial {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : Tube K) :
    Canon.SpatialFramedLink :=
  ⟨K.toPeriodOne, Canon.Link.normalField S.toPeriodOne 1,
    S.isOpenTubeFamily_toPeriodOne.isFraming_normalField⟩

/-- The framing numbers of the radii are the linking numbers of the core pairs. -/
theorem framingNumber_toSpatial {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : Tube K)
    (i : Fin n) : S.toSpatial.framingNumber i = (S.corePair i).linkingNumber 0 1 :=
  Canon.Link.HasTubeFramings.framingNumber_eq
    ((S.hasTubeFramings_toPeriodOne_iff _).2 fun _ => rfl) i

end Knot.Tube

end
