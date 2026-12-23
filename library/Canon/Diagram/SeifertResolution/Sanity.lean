/-
Tests for the Seifert resolution of an oriented link diagram.
-/
import Canon.Diagram.SeifertResolution
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Positive
import Canon.Diagram.Resolve
import Canon.Diagram.Resolve.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Lee.Positive

/-!
# Tests for the Seifert resolution

The state `Diagram.PD.seifertResolution D o` is computed for the standard diagrams of the two
trefoils, of the Hopf link with both relative orientations, of the figure-eight knot, where two
crossings are positive and two are negative, and of the unknot with two crossings; their Seifert
circles are counted.  In general the smoothing of this state joins every dart at which a strand
arrives to a dart at which a strand leaves, and it is the only state with this property; it is
the all-`0` state exactly for a positive diagram; it does not change when all strands are
reversed; and it is the state `Diagram.PD.orientedState`, which is defined from the directions
of the strands.
-/

namespace Diagram

namespace PD

namespace SeifertResolutionSanity

open Diagram.Example

/-! ### The resolution of a crossing -/

/-- Property. The Seifert resolution takes the 0-resolution exactly at the positive crossings. -/
theorem seifertResolution_eq_false_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.seifertResolution o c = false ↔ D.sign o c = 1 := by
  unfold seifertResolution
  rcases D.sign_eq_one_or o c with h | h <;> rw [h] <;> decide

/-- Property. The Seifert resolution takes the 1-resolution exactly at the negative crossings. -/
theorem seifertResolution_eq_true_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.seifertResolution o c = true ↔ D.sign o c = -1 := by
  unfold seifertResolution
  exact decide_eq_true_iff

/-! ### Compatibility with the orientation -/

/-- Link. The Seifert resolution is the state `Diagram.PD.orientedState`, which chooses at every
crossing the smoothing that respects the directions of the strands. -/
theorem seifertResolution_eq_orientedState (D : PD) (o : D.Orientation) :
    D.seifertResolution o = D.orientedState o :=
  funext fun c => (D.orientedState_eq_decide_sign o c).symm

/-- Property. Every crossing is resolved compatibly with the orientation: each arc of the
smoothing of the Seifert resolution joins a dart at which a strand arrives to a dart at which a
strand leaves, so that the circles of the resolution inherit an orientation. -/
theorem out_smooth_seifertResolution (D : PD) (o : D.Orientation) (d : D.Dart) :
    o.out (D.smooth (D.seifertResolution o) d) = !o.out d := by
  rw [seifertResolution_eq_orientedState]
  exact ResolveSanity.out_smooth_orientedState D o d

/-- Property. The Seifert resolution is the only state whose smoothing is compatible with the
orientation. -/
theorem eq_seifertResolution (D : PD) (o : D.Orientation) (s : D.State)
    (h : ∀ d, o.out (D.smooth s d) = !o.out d) : s = D.seifertResolution o := by
  rw [seifertResolution_eq_orientedState]
  exact ResolveSanity.eq_orientedState D o s h

/-- Property. Reversing all strands does not change the signs of the crossings, and so does not
change the Seifert resolution. -/
theorem seifertResolution_reverse (D : PD) (o : D.Orientation) :
    D.seifertResolution (BasicTest.reverse o) = D.seifertResolution o := by
  funext c
  unfold seifertResolution
  rw [BasicTest.sign_reverse]

/-! ### Positive and negative diagrams -/

/-- Value. For a diagram all of whose crossings are positive, the Seifert resolution is the
0-resolution at every crossing, the vertex of the cube with no `1`; and only then. -/
theorem seifertResolution_eq_zero_iff (D : PD) (o : D.Orientation) :
    (D.seifertResolution o = fun _ => false) ↔ D.IsPositive o := by
  constructor
  · intro h c
    exact (seifertResolution_eq_false_iff D o c).1 (congrFun h c)
  · intro h
    funext c
    exact (seifertResolution_eq_false_iff D o c).2 (h c)

/-- Value. For a diagram all of whose crossings are negative, the Seifert resolution is the
1-resolution at every crossing. -/
theorem seifertResolution_of_forall_sign_eq_neg_one (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = -1) : D.seifertResolution o = fun _ => true :=
  funext fun c => (seifertResolution_eq_true_iff D o c).2 (h c)

/-! ### Values -/

/-- Value. The standard diagram of the left-handed trefoil, with three negative crossings, has
the all-`1` Seifert resolution, and the diagram of the right-handed trefoil, with three positive
crossings, the all-`0` one; each has two Seifert circles. -/
theorem seifertResolution_trefoil :
    trefoilLeft.seifertResolution trefoilLeftOrientation = (fun _ => true) ∧
      trefoilRight.seifertResolution trefoilRightOrientation = (fun _ => false) ∧
      trefoilLeft.numCircles (trefoilLeft.seifertResolution trefoilLeftOrientation) = 2 ∧
      trefoilRight.numCircles (trefoilRight.seifertResolution trefoilRightOrientation) = 2 := by
  decide

/-- Value. The Hopf link diagram: with the orientation for which both crossings are positive the
Seifert resolution is the all-`0` state, and with one component reversed, where both crossings
are negative, it is the all-`1` state.  Both have two Seifert circles. -/
theorem seifertResolution_hopf :
    hopf.seifertResolution hopfOrientation = (fun _ => false) ∧
      hopf.seifertResolution hopfOrientationNeg = (fun _ => true) ∧
      hopf.numCircles (hopf.seifertResolution hopfOrientation) = 2 ∧
      hopf.numCircles (hopf.seifertResolution hopfOrientationNeg) = 2 := by
  decide

/-- Value. The standard diagram of the figure-eight knot has two positive and two negative
crossings: its Seifert resolution takes the 0-resolution at the first two crossings and the
1-resolution at the last two, it is neither the all-`0` nor the all-`1` state, and it has three
Seifert circles. -/
theorem seifertResolution_figureEight :
    (fun c : Fin 4 => figureEight.seifertResolution figureEightOrientation c) =
        ![false, false, true, true] ∧
      figureEight.numCircles (figureEight.seifertResolution figureEightOrientation) = 3 := by
  decide

/-- Value. The diagram of the unknot with two crossings, one positive and one negative, has three
Seifert circles, and the diagrams of the unknot with one crossing have two. -/
theorem seifertResolution_unknot :
    (fun c : Fin 2 => twoCrossingUnknot.seifertResolution twoCrossingUnknotOrientation c) =
        ![false, true] ∧
      twoCrossingUnknot.numCircles
        (twoCrossingUnknot.seifertResolution twoCrossingUnknotOrientation) = 3 ∧
      (fun c : Fin 1 => kink.seifertResolution kinkOrientation c) = ![false] ∧
      kink.numCircles (kink.seifertResolution kinkOrientation) = 2 ∧
      (fun c : Fin 1 => kinkNeg.seifertResolution kinkNegOrientation c) = ![true] ∧
      kinkNeg.numCircles (kinkNeg.seifertResolution kinkNegOrientation) = 2 := by
  decide

/-- Non-example. The all-`0` state of the diagram of the left-handed trefoil is not compatible
with the orientation: it is not the Seifert resolution, and it has three circles, not two. -/
theorem seifertResolution_trefoilLeft_ne :
    trefoilLeft.seifertResolution trefoilLeftOrientation ≠ (fun _ => false) ∧
      trefoilLeft.numCircles (fun _ => false) = 3 := by
  decide

end SeifertResolutionSanity

end PD

end Diagram
