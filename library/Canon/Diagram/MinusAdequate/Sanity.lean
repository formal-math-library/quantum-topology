/-
Tests of minus-adequate diagrams.
-/
import Canon.Diagram.MinusAdequate
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Adequate.Sanity
import Canon.Diagram.PlusMinusAdequate
import Canon.Diagram.PlusMinusAdequate.Sanity
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.SwitchCount

/-!
# Tests of minus-adequate diagrams

The condition in the notation `D(J)` for the state of a set `J` of crossings; the link with
`Diagram.PD.IsBAdequate`, the condition that the state graph of the all-`B` state has no loop;
standard diagrams that are `−`adequate and diagrams that are not, with their numbers of circles;
what the failure of the condition means; mirror images, relabellings, and reduced alternating
diagrams; and the link with `Diagram.PD.IsPlusMinusAdequate`, adequacy by the count of circles.
-/

namespace Diagram.PD.MinusAdequate.Sanity

open Example

/-! ### The states `D(J)` -/

/-- The state `D(J)` of a set `J` of crossings: the positive smoothing, the `A`-smoothing, at the
crossings of `J` and the negative smoothing, the `B`-smoothing, at the other crossings.  A state
is the indicator of the crossings that get the `B`-smoothing. -/
def stateOfPositive (D : PD) (J : Finset D.Crossing) : D.State := fun c => decide (c ∉ J)

/-- The state `D(∅)` is the all-`B` state. -/
theorem stateOfPositive_empty (D : PD) : stateOfPositive D ∅ = fun _ => true := by
  funext c
  simp [stateOfPositive]

/-- The state `D({a})` is the all-`B` state with the smoothing changed at `a`. -/
theorem stateOfPositive_singleton (D : PD) (a : D.Crossing) :
    stateOfPositive D {a} = Function.update (fun _ => true) a false := by
  funext c
  by_cases hc : c = a
  · subst hc
    simp [stateOfPositive]
  · simp [stateOfPositive, hc]

/-- The condition in the notation of the states `D(J)`, as an equation between integers: a
diagram is `−`adequate exactly when `|D({a})| = |D(∅)| - 1` for every crossing `a`. -/
theorem isMinusAdequate_iff_stateOfPositive (D : PD) :
    D.IsMinusAdequate ↔ ∀ a : D.Crossing,
      (D.numCircles (stateOfPositive D {a}) : ℤ) = (D.numCircles (stateOfPositive D ∅) : ℤ) - 1 := by
  unfold IsMinusAdequate
  refine forall_congr' fun a => ?_
  rw [stateOfPositive_empty, stateOfPositive_singleton]
  omega

/-! ### The state graph -/

/-- Link with `Diagram.PD.IsBAdequate`: a diagram is `−`adequate exactly when the state graph of
its all-`B` state has no loop. -/
theorem isMinusAdequate_iff_isBAdequate (D : PD) : D.IsMinusAdequate ↔ D.IsBAdequate :=
  D.isBAdequate_iff_numCircles.symm

/-- A diagram is `−`adequate exactly when at every crossing the two arcs of the `B`-smoothing lie
on different circles of the all-`B` state. -/
theorem isMinusAdequate_iff_dartCircle_ne (D : PD) :
    D.IsMinusAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => true) (c, 0) ≠ D.dartCircle (fun _ => true) (c, 2) := by
  rw [isMinusAdequate_iff_isBAdequate]
  exact D.isBAdequate_iff_dartCircle_ne

/-- A diagram fails to be `−`adequate exactly when changing the smoothing at some crossing of the
all-`B` state does not lower the number of circles. -/
theorem not_isMinusAdequate_iff (D : PD) :
    ¬ D.IsMinusAdequate ↔ ∃ a : D.Crossing,
      D.numCircles (fun _ => true) ≤ D.numCircles (Function.update (fun _ => true) a false) := by
  rw [isMinusAdequate_iff_dartCircle_ne, not_forall]
  refine exists_congr fun c => ?_
  rw [not_not]
  exact D.dartCircle_eq_iff_numCircles_le (fun _ => true) c

/-- On a planar diagram, the condition fails exactly when changing the smoothing at some crossing
of the all-`B` state gives one circle more. -/
theorem not_isMinusAdequate_iff_of_isPlanar {D : PD} (hD : D.IsPlanar) :
    ¬ D.IsMinusAdequate ↔ ∃ a : D.Crossing,
      D.numCircles (Function.update (fun _ => true) a false) =
        D.numCircles (fun _ => true) + 1 := by
  rw [not_isMinusAdequate_iff]
  refine exists_congr fun c => ?_
  have h := hD.numCircles_update (fun _ => true) c
  have e : Function.update (fun _ : D.Crossing => true) c (!true) =
      Function.update (fun _ => true) c false := rfl
  rw [e] at h
  omega

/-! ### Examples -/

/-- The standard diagrams of the two trefoils, of the figure-eight knot and of the Hopf link are
`−`adequate. -/
theorem isMinusAdequate_standard :
    trefoilLeft.IsMinusAdequate ∧ trefoilRight.IsMinusAdequate ∧ figureEight.IsMinusAdequate ∧
      hopf.IsMinusAdequate := by
  decide

/-- Values: in the standard diagram of the right-handed trefoil the all-`B` state has three
circles and every state `D({a})` has two; for the left-handed trefoil the numbers are two and
one. -/
theorem numCircles_trefoil :
    (trefoilRight.numCircles (fun _ => true) = 3 ∧
        ∀ a, trefoilRight.numCircles (Function.update (fun _ => true) a false) = 2) ∧
      trefoilLeft.numCircles (fun _ => true) = 2 ∧
        ∀ a, trefoilLeft.numCircles (Function.update (fun _ => true) a false) = 1 := by
  decide

/-- A diagram without crossings is `−`adequate: there is no crossing to test. -/
theorem isMinusAdequate_unlink (k : ℕ) : (unlink k).IsMinusAdequate := fun a => a.elim0

/-- The diagram of the unknot with one negative crossing is `−`adequate: its all-`B` state has
two circles, and the state `D({a})` has one. -/
theorem isMinusAdequate_kinkNeg :
    kinkNeg.IsMinusAdequate ∧ kinkNeg.numCircles (fun _ => true) = 2 ∧
      ∀ a, kinkNeg.numCircles (Function.update (fun _ => true) a false) = 1 := by
  decide

/-- The crossing of the diagram `kink` is positive and the crossing of the diagram `kinkNeg` is
negative, for the right-handed rule of `Diagram.PD.sign`. -/
theorem sign_kink :
    (∀ c, kink.sign kinkOrientation c = 1) ∧ ∀ c, kinkNeg.sign kinkNegOrientation c = -1 := by
  decide

/-! ### Non-examples -/

/-- The diagram of the unknot with one positive crossing is not `−`adequate: its all-`B` state is
a single circle, and the state `D({a})` has two circles, one more and not one less. -/
theorem not_isMinusAdequate_kink :
    ¬ kink.IsMinusAdequate ∧ kink.numCircles (fun _ => true) = 1 ∧
      ∀ a, kink.numCircles (Function.update (fun _ => true) a false) = 2 := by
  decide

/-- The diagram of the unknot with two crossings in which one strand lies above the other is not
`−`adequate: one crossing lowers the number of circles of the all-`B` state from two to one, the
other raises it to three. -/
theorem not_isMinusAdequate_twoCrossingUnknot :
    ¬ twoCrossingUnknot.IsMinusAdequate ∧ twoCrossingUnknot.numCircles (fun _ => true) = 2 ∧
      (∃ a, twoCrossingUnknot.numCircles (Function.update (fun _ => true) a false) = 3) ∧
      ∃ a, twoCrossingUnknot.numCircles (Function.update (fun _ => true) a false) = 1 := by
  decide

/-- The standard diagram of the knot `8_19`, all of whose crossings are positive, is not
`−`adequate. -/
theorem not_isMinusAdequate_knot819 : ¬ knot819.IsMinusAdequate := by decide +kernel

/-! ### Properties -/

/-- The mirror image of a diagram is `−`adequate exactly when the diagram satisfies the same
condition for the all-`A` state: every change of one smoothing of the all-`A` state loses one
circle. -/
theorem isMinusAdequate_mirror (D : PD) :
    D.mirror.IsMinusAdequate ↔ ∀ a : D.Crossing,
      D.numCircles (Function.update (fun _ => false) a true) + 1 = D.numCircles fun _ => false := by
  rw [isMinusAdequate_iff_isBAdequate, D.isBAdequate_mirror]
  exact D.isAAdequate_iff_numCircles

/-- The condition does not depend on the labelling of the crossings and darts. -/
theorem isMinusAdequate_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsMinusAdequate) :
    D'.IsMinusAdequate := by
  rw [isMinusAdequate_iff_isBAdequate] at hD ⊢
  exact AdequateSanity.isBAdequate_of_iso h hD

/-- All reduced alternating diagrams are `−`adequate. -/
theorem isMinusAdequate_of_isAlternating_of_isReduced {D : PD} (ha : D.IsAlternating)
    (hr : D.IsReduced) : D.IsMinusAdequate :=
  (isMinusAdequate_iff_isBAdequate D).2
    (AdequateSanity.isAdequate_of_isAlternating_of_isReduced ha hr).2

/-- An adequate diagram is `−`adequate; the diagram of the unknot with one negative crossing is
`−`adequate and not adequate. -/
theorem isMinusAdequate_of_isAdequate {D : PD} (h : D.IsAdequate) : D.IsMinusAdequate :=
  (isMinusAdequate_iff_isBAdequate D).2 h.2

/-- The sign of the crossings fixes which smoothing is the negative one: a planar diagram with
an orientation for which all crossings are negative is `−`adequate, because its all-negative
state then consists of its Seifert circles.  The diagram of the unknot with one positive
crossing shows that this fails for positive crossings (`not_isMinusAdequate_kink`,
`sign_kink`). -/
theorem isMinusAdequate_of_sign_eq_neg_one {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (h : ∀ c, D.sign o c = -1) : D.IsMinusAdequate :=
  (isMinusAdequate_iff_isBAdequate D).2 (AdequateSanity.isBAdequate_of_sign_eq_neg_one hD o h)

/-- Every blackboard cable of a `−`adequate diagram is `−`adequate, whatever the number of
parallel copies. -/
theorem isMinusAdequate_cable {D : PD} (h : D.IsMinusAdequate) (k : ℕ) :
    (D.cable fun _ => k).IsMinusAdequate :=
  (isMinusAdequate_iff_isBAdequate _).2
    (AdequateSanity.isBAdequate_cable_of_isBAdequate ((isMinusAdequate_iff_isBAdequate D).1 h) k)

/-- Link with `Diagram.PD.IsPlusMinusAdequate`, adequacy by the count of circles: a diagram is
adequate in that sense exactly when the diagram and its mirror image are both `−`adequate. -/
theorem isPlusMinusAdequate_iff (D : PD) :
    D.IsPlusMinusAdequate ↔ D.mirror.IsMinusAdequate ∧ D.IsMinusAdequate := by
  rw [PlusMinusAdequateSanity.isPlusMinusAdequate_iff_isAdequate, isMinusAdequate_iff_isBAdequate,
    isMinusAdequate_iff_isBAdequate, D.isBAdequate_mirror]
  rfl

end Diagram.PD.MinusAdequate.Sanity
