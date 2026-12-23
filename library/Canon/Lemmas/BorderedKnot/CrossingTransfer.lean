/-
How vanishing passes from the inputs to the output at a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingRelations

/-!
# Vanishing inputs at a positive crossing, locally

If the weight of the inputs of a term of the bimodule of a positive crossing vanishes, then so
does its output.  In the window this says that the criterion for the inputs gives the criterion
for the output with the same runs from outside; for the borderline terms with two inputs the
output is the first input followed by a weight that vanishes with the second.  The file also
compares the rules with the ones that are read off the signs of the weight differences.

## Main results

* `BorderedKnot.CrossingLocal.dead_oneInput`, `BorderedKnot.CrossingLocal.dead_removing`,
  `BorderedKnot.CrossingLocal.dead_twoInput`, `BorderedKnot.CrossingLocal.killed_borderline`:
  vanishing passes to the output.
* `BorderedKnot.CrossingLocal.balanced_oneInput` and its companions: the outputs have possible
  weights.
* `BorderedKnot.CrossingLocal.moves_iff`, `BorderedKnot.CrossingLocal.changes_iff_or_dead`: the
  rules by signs.
-/

namespace BorderedKnot.CrossingLocal

open SliceState Corner

/-- A term with one input has a vanishing output when the input vanishes. -/
theorem dead_oneInput {X Y : Corner} {x y : Window} {p q : ℤ} {L R : Prop} (hx : Bits x)
    (hy : Bits y) (hX : FitsWindow X x) (h : Balanced x y p q) (h1 : OneInput X Y x y p q)
    (hk : x.Killed y p q L R) : Dead X Y x y p q L R := by
  cases X <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term removing an exterior generator has a vanishing output when the input vanishes; `b`
says whether the generator is the left one. -/
theorem dead_removing {b : Bool} {Y : Corner} {x y : Window} {p q : ℤ} {L R : Prop}
    (hx : Bits x) (hy : Bits y) (hX : FitsWindow .south x) (h : Balanced x y p q)
    (h1 : Removing b Y x y (p + riseI b) (q + riseJ b)) (hk : x.Killed y p q L R) :
    Dead .south Y x y (p + riseI b) (q + riseJ b) L R := by
  cases b <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term with two inputs that is not borderline has a vanishing output when the two inputs
together vanish. -/
theorem dead_twoInput {Y : Corner} {x z y : Window} {p q r s : ℤ} {L R : Prop} (hx : Bits x)
    (hy : Bits y) (hX : FitsWindow .south x) (h : Balanced x z p q) (h' : Balanced z y r s)
    (h1 : TwoInput .south Y x z y p q r s)
    (hb : ¬ Borderline (gapI x z) (gapJ x z) p q (gapI z y) (gapJ z y) r s Y)
    (hk : x.Killed y (p + r) (q + s) L R) : Dead .south Y x y (p + r) (q + s) L R := by
  cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The weight left of the output of a borderline term after its first input vanishes with the
second input. -/
theorem killed_borderline {Y : Corner} {x z y : Window} {p q r s : ℤ} {L R : Prop}
    (hz : Bits z) (hy : Bits y) (hX : FitsWindow .south x) (hY : FitsWindow Y y)
    (h' : Balanced z y r s)
    (hb : Borderline (gapI x z) (gapJ x z) p q (gapI z y) (gapJ z y) r s Y)
    (hk : z.Killed y r s L R) :
    z.Killed (leftWindow Y y) (outI .south Y (q + s) - p) (outJ .south Y (p + r) - q) L R := by
  cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The weight left of the output of a borderline term after its first input is possible. -/
theorem balanced_borderline {Y : Corner} {x z y : Window} {p q r s : ℤ}
    (hX : FitsWindow .south x) (hY : FitsWindow Y y) (h' : Balanced z y r s)
    (hb : Borderline (gapI x z) (gapJ x z) p q (gapI z y) (gapJ z y) r s Y) :
    Balanced z (leftWindow Y y) (outI .south Y (q + s) - p) (outJ .south Y (p + r) - q) := by
  cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term without inputs has a possible output. -/
theorem balanced_noInput {X : Corner} {x : Window} (hX : FitsWindow X x) (h1 : NoInput X) :
    Balanced (leftWindow X x) (leftWindow .south x) (outI X .south 0) (outJ X .south 0) := by
  cases X <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term with one input has a possible output. -/
theorem balanced_oneInput {X Y : Corner} {x y : Window} {p q : ℤ}
    (hX : FitsWindow X x) (h : Balanced x y p q) (h1 : OneInput X Y x y p q) :
    Balanced (leftWindow X x) (leftWindow Y y) (outI X Y q) (outJ X Y p) := by
  cases X <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term removing an exterior generator has a possible output. -/
theorem balanced_removing {b : Bool} {Y : Corner} {x y : Window} {p q : ℤ}
    (hX : FitsWindow .south x) (h : Balanced x y p q)
    (h1 : Removing b Y x y (p + riseI b) (q + riseJ b)) :
    Balanced (leftWindow .south x) (leftWindow Y y) (outI .south Y (q + riseJ b))
      (outJ .south Y (p + riseI b)) := by
  cases b <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- A term with two inputs has a possible output. -/
theorem balanced_twoInput {Y : Corner} {x z y : Window} {p q r s : ℤ}
    (hX : FitsWindow .south x) (h : Balanced x z p q) (h' : Balanced z y r s)
    (h1 : TwoInput .south Y x z y p q r s) :
    Balanced (leftWindow .south x) (leftWindow Y y) (outI .south Y (q + s))
      (outJ .south Y (p + r)) := by
  cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- Between close windows one input acts between corners other than south by the signs of the
weight difference. -/
theorem moves_iff {X Y : Corner} {x y : Window} {p q : ℕ}
    (hX : FitsWindow X x) (hY : FitsWindow Y y) (h : Admissible x y p q) (hS : X ≠ .south) :
    crossingMoves p q X Y ↔ OneInput X Y x y p q := by
  cases X <;> cases Y <;> simp only [crossingMoves, ne_eq, not_true_eq_false] at * <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The weight differences change their sign over two inputs, in the sense of the rule of the
positive crossing. -/
def Changes (Y : Corner) (p q r s : ℕ) : Prop :=
  compare p q ≠ .eq ∧
    ((compare (p + r) (q + s) ≠ .eq ∧ compare (p + r) (q + s) ≠ compare p q) ∨
      (compare (p + r) (q + s) = .eq ∧
        ((compare p q = .gt ∧ Y = .east) ∨ (compare p q = .lt ∧ Y = .west))))

-- A case analysis over the windows and corners.
set_option maxHeartbeats 800000 in
/-- The rule by changes of sign gives the terms with two inputs and otherwise only terms whose
output vanishes. -/
theorem changes_iff_or_dead {Y : Corner} {x z y : Window} {p q r s : ℕ} {L R : Prop}
    (hx : Bits x) (hz : Bits z) (hy : Bits y) (hX : FitsWindow .south x) (hY : FitsWindow Y y)
    (h : Admissible x z p q) (h' : Admissible z y r s) (hS : Y ≠ .south) :
    (Changes Y p q r s ↔ TwoInput .south Y x z y p q r s) ∨
      Dead .south Y x y (p + r : ℤ) (q + s : ℤ) L R := by
  simp only [Changes, ne_eq, Nat.compare_eq_eq, Nat.compare_eq_lt, Nat.compare_eq_gt]
  rcases lt_trichotomy p q with e | e | e <;>
    rcases lt_trichotomy (p + r) (q + s) with f | f | f <;>
    simp only [Nat.compare_eq_eq.2, Nat.compare_eq_lt.2, Nat.compare_eq_gt.2, e, f] <;>
    cases Y <;> simp only [reduceCtorEq, not_false_eq_true, and_true, and_false, or_false,
      false_or, not_true_eq_false, false_and, true_and, ne_eq] at * <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, Dead,
      Balanced, riseI, riseJ, Bits, FitsWindow, Admissible, outI, outJ, shiftI, shiftJ,
      leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Killed, Window.Far,
      Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

end BorderedKnot.CrossingLocal
