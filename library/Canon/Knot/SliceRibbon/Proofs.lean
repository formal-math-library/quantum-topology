/-
The theorem of Greene and Jabuka.
-/
import Canon.Bridge.Proofs.Knot.PretzelColourBound
import Canon.Bridge.Proofs.Knot.PretzelSliceRibbon
import Canon.Knot.SliceRibbon.Statements

/-!
# Slice pretzel knots with three odd parameters are ribbon

## Main results

* `Knot.isSlice_iff_isRibbonKnot_of_isPretzel_proved`.
-/

open Metric
open scoped Manifold

namespace Knot

/-- The theorem of Greene and Jabuka, proved.

Route: the symmetries of pretzel knots and the square determinant of a slice knot give a normal
form `P(a, b, -c)` (`IsPretzel.exists_normalForm`, with `IsPretzel.exists_eq_neg_sq_of_isSlice`,
which also replaces the source's lemma on signatures), and `P(a, b, c)` with two opposite parameters
is ribbon, Herald's proposition of the source (`isRibbonKnot_of_isPretzel_of_add_eq_zero`).  The
double cover of the ball along the disc, for which the source cites Kauffman, is the filling of
`CassonGordon.exists_sliceCharacterFilling`.
Departures: the ribbon disc of Herald's proposition is swept out by a turning arc
(`exists_isRibbonKnot_turned`), where the source attaches a band that leaves an unlink.  Donaldson's
diagonalisation theorem, plumbings, the correction terms of Heegaard Floer homology and Lisca's
theorem on two-bridge knots are not used.  Instead the signatures of Casson and Gordon bound the
colours of the characters killed by the disc (`IsPretzel.hasBoundedColours`) and arithmetic leaves
three cases (`PretzelColour.eq_or_family_of_isBounded`): two opposite parameters; the family
`P(1, q, -q - 4)`, ribbon by a flype to the first case (`IsPretzel.one_to_neg_one`); and
quasipositive knots, not slice by Rasmussen's invariant (`IsPretzel.not_isSlice_of_lt`). -/
theorem isSlice_iff_isRibbonKnot_of_isPretzel_proved {p q r : ℤ} (hp : Odd p) (hq : Odd q)
    (hr : Odd r) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsPretzel [p, q, r] K) : IsSlice K ↔ IsRibbonKnot K :=
  ⟨hK.isRibbonKnot_of_colours
      (fun ha hb hc hao hbo hco hm h hS => h.hasBoundedColours ha hb hc hao hbo hco hm hS)
      hp hq hr,
    isSlice_of_ribbon⟩

end Knot
