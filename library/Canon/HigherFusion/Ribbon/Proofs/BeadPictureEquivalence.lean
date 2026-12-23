import Canon.HigherFusion.Ribbon.Proofs.BeadCentre
import Canon.HigherFusion.Ribbon.Proofs.BeadFibration
import Canon.HigherFusion.Ribbon.Proofs.BeadRescale
import Canon.HigherFusion.Ribbon.Proofs.BeadSqueeze
import Canon.HigherFusion.Ribbon.Proofs.PictureEquivalence

/-!
# Pictures into standard cells and tangles with beads

The tangle with beads of a picture with the rotation `1` into a standard cell is the framed tangle
of the picture folded onto the cell of one point, with the gaps as colours and the height read
along it.  It factors through spread tubes with beads, so it is a homotopy equivalence over the
parameters, as the tangles with beads of those tubes form a trivial fibration.

## Main definitions

* `HigherFusion.IntoSimplex.beadTangle`, `HigherFusion.intoBeadTangle`: the tangle with beads.

## Main results

* `HigherFusion.IntoSimplex.beadTangle_toFramedTangleSimplex`, `beadTangle_colour`,
  `beadTangle_height`: its data.
* `HigherFusion.isFibreHomotopyEquivalence_intoBeadTangle`
-/

open CategoryTheory Opposite

noncomputable section

namespace HigherFusion

variable {J : Cell} {len : Fin 3 → ℕ} {p : ℕ}

namespace IntoSimplex

/-- The tangle with beads of a picture into a standard cell: that of the centre of its spread
tube. -/
def beadTangle (a : IntoSimplex len J p) : BeadTangleSimplex (GapColour len) (len 2) J p :=
  a.toBeadSpread.centre.toBeadTangle

/-- Its framed tangle is that of the folded picture. -/
theorem beadTangle_toFramedTangleSimplex (a : IntoSimplex len J p) :
    a.beadTangle.toFramedTangleSimplex = a.fold.framedTangle :=
  a.fold.centre_toFramedTangle

/-- Its colour is the gap, on the tangle. -/
theorem beadTangle_colour (a : IntoSimplex len J p) :
    a.beadTangle.colour = colourOn a.fold.tangle.points a.colour :=
  congrArg (fun s : FramedTangleSimplex J p => colourOn s.toTangleSimplex.points a.colour)
    a.beadTangle_toFramedTangleSimplex

/-- Its height is that of the picture, on the tangle. -/
theorem beadTangle_height (a : IntoSimplex len J p) :
    a.beadTangle.height = a.fold.tangle.points.indicator a.height :=
  congrArg (fun s : FramedTangleSimplex J p => s.toTangleSimplex.points.indicator a.height)
    a.beadTangle_toFramedTangleSimplex

end IntoSimplex

variable (J len)

/-- The tangles with beads of pictures into standard cells, over the parameters. -/
def intoBeadTangle : intoSSet J len ⟶ beadTangleSSet (GapColour len) (len 2) J :=
  intoSpread J len ≫ beadCentre (GapColour len) (len 2) J ≫
    beadAlignedToTangle (GapColour len) (len 2) J

/-- **Pictures into standard cells are tangles with beads up to homotopy over the parameters.** -/
theorem isFibreHomotopyEquivalence_intoBeadTangle :
    IsFibreHomotopyEquivalence (intoProj J len) (beadTangleProj (GapColour len) (len 2) J)
      (intoBeadTangle J len) :=
  IsFibreHomotopyEquivalence.comp
    ⟨intoSpread_proj J len, spreadInto J len, spreadInto_proj J len,
      fibreHomotopic_intoSpread_spreadInto J len, fibreHomotopic_spreadInto_intoSpread J⟩
    ((isFibreHomotopyEquivalence_beadCentre (GapColour len) (len 2) J).comp
      (.of_rlp (beadAlignedToSpread_proj (GapColour len) (len 2) J).symm
        (rlp_beadAlignedToTangle (GapColour len) (len 2) J)))

end HigherFusion

end
