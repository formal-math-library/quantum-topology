/-
The knots rounding the last companion polygon have nonzero Rasmussen invariant.
-/
import Canon.Knot.ConwayKnot.Proofs.CommonCode
import Canon.Knot.ConwayKnot.Proofs.CompanionPolygon
import Canon.Knot.PiccirilloKnot.Proofs.NonzeroInvariant
import Canon.Lemmas.Knot.CompanionChain.Finish
import Canon.Lemmas.Knot.CompanionChain.FinishDrawing
import Canon.Lemmas.Knot.CompanionChain.Partner
import Canon.Lemmas.Knot.CompanionChain.PartnerDrawing
import Canon.Lemmas.Knot.CompanionChain.ValidPartner

/-!
# The invariant of the last companion

* `Knot.CompanionChain.rasmussenInvariant_finish_ne_zero`: the knots rounding the last companion
  polygon have nonzero Rasmussen invariant, since checked steps move it and the mirrored drawing of
  Piccirillo's knot to drawings of one code.
-/

open scoped Manifold
open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- **The invariant of the last companion does not vanish.** -/
theorem rasmussenInvariant_finish_ne_zero (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : IsRoundedBy (realLink (stateLists 1 [finish.getD 1 []])) K) :
    rasmussenInvariant K.toSphere ≠ 0 :=
  rasmussenInvariant_ne_zero_of_common_code piccirilloKnot_rasmussenInvariant_ne_zero_proved.2
    FinishDrawing.draws PartnerDrawing.draws (by decide) (e := finish19.getD 0 [])
    embedded_companion finish_run ⟨0, by decide +kernel⟩ (by decide) (e' := partner8.getD 0 [])
    rfl isValid_partnerPolygon partner_run ⟨0, by decide +kernel⟩ hK

end Knot.CompanionChain
