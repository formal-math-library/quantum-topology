/-
The first component of the chain of the companion is a Conway knot.
-/
import Canon.Knot.ConwayKnot.Proofs.States
import Canon.Lemmas.Knot.CompanionChain.ConwayMoves1
import Canon.Lemmas.Knot.CompanionChain.ConwayMoves2

/-!
# The Conway knot at the start of the chain of the companion

The first state of the run is `Knot.ConwayStartPolygon.vertex`, which draws the code of the Conway
knot.

## Main results

* `Knot.CompanionChain.isConwayKnot_conway`: knots rounding the last state of the run are Conway
  knots.
-/

open scoped Manifold
open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- **The knot at the start of the chain is a Conway knot.** -/
theorem isConwayKnot_conway {l : List IntPoint} (h : (conway8.getD 0 []).IsRotated l)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l])) K) : IsConwayKnot K.toSphere :=
  isConwayKnot_of_run ConwayStartPolygon.isValid ConwayStartPolygon.draws (List.IsRotated.refl _)
    (append_run conway_run1 <| append_run conway_run2 <| append_run conway_run3 <|
      append_run conway_run4 <| append_run conway_run5 <| append_run conway_run6 <|
        append_run conway_run7 conway_run8) h hK

end Knot.CompanionChain
