/-
Tests for the total writhe of an oriented link diagram.
-/
import Canon.Diagram.TotalWrithe
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Positive
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.MoveWrithe

/-!
# Tests for the total writhe

The number `Diagram.PD.totalWrithe D o` is computed for the standard diagrams of the two
trefoils, of the Hopf link with both relative orientations, of the figure-eight knot, of the knot
`8_19` and of the unknot with no crossing and with one crossing.  It is the sum of the local
writhes of the crossings; it does not change when all strands are reversed and changes its sign
under the mirror image; it has the parity of the number of crossings and is at most that number
in absolute value, with equality to it exactly for a positive diagram; an oriented first
Reidemeister move changes it by `1` or `-1`, so that it is not an invariant of the link, and an
oriented second move keeps it.  It is the number `Diagram.PD.writhe`.
-/

namespace Diagram

namespace PD

namespace TotalWritheSanity

open Diagram.Example

/-! ### The sum of the local writhes -/

/-- Link. The total writhe is the writhe `Diagram.PD.writhe`, the sum of the signs of the
crossings. -/
theorem totalWrithe_eq_writhe (D : PD) (o : D.Orientation) : D.totalWrithe o = D.writhe o :=
  (BasicTest.writhe_eq_sub D o).symm

/-- Property. The total writhe is the sum over the crossings of the local writhe, `+1` at a
positive crossing and `-1` at a negative crossing. -/
theorem totalWrithe_eq_sum (D : PD) (o : D.Orientation) :
    D.totalWrithe o = ∑ c : D.Crossing, if D.sign o c = 1 then (1 : ℤ) else -1 := by
  rw [totalWrithe_eq_writhe]
  unfold PD.writhe
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases D.sign_eq_one_or o c with h | h <;> rw [h] <;> decide

/-- The numbers of positive and of negative crossings add up to the number of crossings. -/
theorem card_sign_add_card_sign (D : PD) (o : D.Orientation) :
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = D.numCrossings := by
  have hdisj : Disjoint (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1)
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) :=
    Finset.disjoint_filter.2 fun c _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have hunion : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) ∪
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = Finset.univ := by
    ext c
    simpa using D.sign_eq_one_or o c
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

/-- Property. The total writhe has the parity of the number of crossings and is at most that
number in absolute value. -/
theorem totalWrithe_parity_and_bound (D : PD) (o : D.Orientation) :
    (D.totalWrithe o - D.numCrossings) % 2 = 0 ∧ |D.totalWrithe o| ≤ D.numCrossings := by
  have h := card_sign_add_card_sign D o
  unfold totalWrithe
  rw [abs_le]
  omega

/-- Property. The total writhe is the number of crossings exactly when all crossings are
positive. -/
theorem totalWrithe_eq_numCrossings_iff (D : PD) (o : D.Orientation) :
    D.totalWrithe o = D.numCrossings ↔ D.IsPositive o := by
  have h := card_sign_add_card_sign D o
  unfold totalWrithe
  constructor
  · intro hw c
    have h0 : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card = 0 := by omega
    rcases D.sign_eq_one_or o c with hc | hc
    · exact hc
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)
        (by rw [Finset.card_eq_zero.1 h0]; exact Finset.notMem_empty c)
  · intro hp
    have h0 : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = ∅ :=
      Finset.filter_false_of_mem fun c _ => by rw [hp c]; decide
    rw [h0, Finset.card_empty] at h ⊢
    omega

/-! ### Reversal, mirror image and Reidemeister moves -/

/-- Property. Reversing all strands does not change the total writhe. -/
theorem totalWrithe_reverse (D : PD) (o : D.Orientation) :
    D.totalWrithe (BasicTest.reverse o) = D.totalWrithe o := by
  rw [totalWrithe_eq_writhe, totalWrithe_eq_writhe, BasicTest.writhe_reverse]

/-- Property. The mirror image, in which every crossing is changed, has the opposite total
writhe. -/
theorem totalWrithe_mirror (D : PD) (o : D.Orientation) :
    D.mirror.totalWrithe (BasicTest.mirrorOrientation o) = -D.totalWrithe o := by
  rw [totalWrithe_eq_writhe, totalWrithe_eq_writhe, BasicTest.writhe_mirror]

/-- Property. An oriented first Reidemeister move, which adds a curl, changes the total writhe
by `1` or by `-1`, the sign of the new crossing: the writhe is an invariant of the diagram and
not of the link. -/
theorem totalWrithe_of_curl (ccw firstOver : Bool) (X Y : Σ D : PD, D.Orientation)
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    Y.1.totalWrithe Y.2 = X.1.totalWrithe X.2 + if (ccw != firstOver) = true then 1 else -1 := by
  rw [totalWrithe_eq_writhe, totalWrithe_eq_writhe]
  exact h.writhe_curl

/-- Property. An oriented second Reidemeister move keeps the total writhe: the two new crossings
have opposite signs. -/
theorem totalWrithe_of_bigon (parallel firstPositive : Bool) (X Y : Σ D : PD, D.Orientation)
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) :
    Y.1.totalWrithe Y.2 = X.1.totalWrithe X.2 := by
  rw [totalWrithe_eq_writhe, totalWrithe_eq_writhe]
  exact h.writhe_bigon

/-! ### Values -/

/-- Value. The standard diagram of the left-handed trefoil, with three negative crossings, has
the total writhe `-3`, and the diagram of the right-handed trefoil has the total writhe `3`;
reversing the knot does not change them. -/
theorem totalWrithe_trefoil :
    trefoilLeft.totalWrithe trefoilLeftOrientation = -3 ∧
      trefoilLeft.totalWrithe trefoilLeftOrientationRev = -3 ∧
      trefoilRight.totalWrithe trefoilRightOrientation = 3 ∧
      trefoilRight.totalWrithe trefoilRightOrientationRev = 3 := by
  decide

/-- Value. The Hopf link diagram has the total writhe `2` with the orientation for which both
crossings are positive, and `-2` when one component is reversed. -/
theorem totalWrithe_hopf :
    hopf.totalWrithe hopfOrientation = 2 ∧ hopf.totalWrithe hopfOrientationNeg = -2 := by
  decide

/-- Value. The standard diagram of the figure-eight knot, with two positive and two negative
crossings, has the total writhe `0`, and the diagram of the knot `8_19`, with eight positive
crossings, has the total writhe `8`. -/
theorem totalWrithe_figureEight_knot819 :
    figureEight.totalWrithe figureEightOrientation = 0 ∧
      knot819.totalWrithe knot819Orientation = 8 := by
  decide

/-- Value. Three diagrams of the unknot: the round circle has the total writhe `0`, and the
diagrams with one positive and with one negative crossing have the total writhes `1` and `-1`. -/
theorem totalWrithe_unknot (o : unknot.Orientation) :
    unknot.totalWrithe o = 0 ∧ kink.totalWrithe kinkOrientation = 1 ∧
      kinkNeg.totalWrithe kinkNegOrientation = -1 := by
  refine ⟨?_, by decide, by decide⟩
  unfold totalWrithe
  rw [Finset.filter_eq_empty_iff.2 fun c => c.elim0, Finset.filter_eq_empty_iff.2 fun c => c.elim0]
  rfl

end TotalWritheSanity

end PD

end Diagram
