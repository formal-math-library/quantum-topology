/-
A lens with a strand through it: the configuration of four crossings behind the third
Reidemeister move.
-/
import Canon.Diagram.Resolve

/-!
# A lens with a strand through it

Two strands `A` and `B` of a diagram that cross twice bound a lens.  If a third strand `C`
passes through the lens, below both (or above both), the four crossings form the braid
`σ₁ σ₂ σ₁ σ₂⁻¹` on three strands.  Smoothing the two crossings of `A` with `B` the way that
follows the braid (each strand stays on its side) gives a diagram in which `C` crosses two
strands that do not cross each other there.  A triangle of three strands, with one strand pushed
once more over another beyond the third, contains such a lens, and the smoothed diagram is the
triangle flipped: this is how the invariance of the Khovanov stable homotopy type under the third
Reidemeister move is reduced to cancellations in a cube with sixteen vertices.

The four crossings are numbered along the braid, from `0` to `3`.  Each is given by one of its
darts, the dart at which the strand coming from the lower left enters it; turning
counterclockwise from this dart one meets the darts at the lower right, at the upper right and
at the upper left.

## Main definitions

* `Diagram.PD.IsLensAt Y mirror a`: the darts `a 0`, …, `a 3` of the code `Y` are the lower left
  darts of four crossings that form the braid `σ₁ σ₂ σ₁ σ₂⁻¹`, or its mirror image.
* `Diagram.PD.lensSmoothed Y mirror p q h`: the code `Y` with the crossings `p` and `q` smoothed
  as the braid prescribes.
-/

namespace Diagram

namespace PD

/-- The darts `a 0`, …, `a 3` of the code `Y` are the lower left darts of four different
crossings which form the braid `σ₁ σ₂ σ₁ σ₂⁻¹` on three strands `A`, `B`, `C`: the crossings `0`
and `2` lie between the first and the second strand of the braid, the crossings `1` and `3`
between the second and the third, and five arcs join them as the braid prescribes.  The
crossings `0` and `3` are the two crossings of `A` with `B`, and `C` crosses `A` at `1` and `B`
at `2`.  At the crossings `0`, `1`, `2` the strand that enters at the lower left passes over, and
at the crossing `3` it passes under, so that `A` lies above `B` and both lie above `C`; for
`mirror = true` over and under are exchanged, which gives the mirror image
`σ₁⁻¹ σ₂⁻¹ σ₁⁻¹ σ₂`. -/
def IsLensAt (Y : PD) (mirror : Bool) (a : Fin 4 → Y.Dart) : Prop :=
  Function.Injective (fun i => (a i).1) ∧
    Y.edge (Y.rot (Y.opp (a 0))) = a 2 ∧ Y.edge (Y.opp (a 0)) = a 1 ∧
    Y.edge (Y.rot (Y.opp (a 1))) = Y.rot (a 2) ∧ Y.edge (Y.opp (a 1)) = Y.rot (a 3) ∧
    Y.edge (Y.opp (a 2)) = a 3 ∧
    ∀ i : Fin 4, Y.isOver (a i) = (decide (i.val < 3) != mirror)

instance (Y : PD) (mirror : Bool) (a : Fin 4 → Y.Dart) : Decidable (Y.IsLensAt mirror a) := by
  unfold IsLensAt; infer_instance

/-- The code `Y` with two different crossings `p` and `q` smoothed: `p` gets the smoothing
`mirror` and `q` the other one.  When `p` and `q` are the crossings `0` and `3` of a lens
(`Diagram.PD.IsLensAt`), these are the smoothings along the braid, which join the lower left
dart of each crossing to its upper left dart. -/
def lensSmoothed (Y : PD) (mirror : Bool) (p q : Y.Crossing) (h : q ≠ p) : PD :=
  (Y.resolve p mirror).resolve (unskip p q h) (!mirror)

end PD

end Diagram
