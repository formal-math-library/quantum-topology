/-
The local cases of the structure relation of the bimodule of a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingLocal

/-!
# The structure relation at a positive crossing, locally

For fixed inputs and end corners all terms of the structure relation of the bimodule of a positive
crossing have the same output, once it is fixed which exterior generators are removed.  So the
relation says that their number is even or that this output vanishes.  This file proves it in
terms of windows: the number is even, or the window shows the output to vanish, given that a
state passed on the way which dips below an outer state at a border sends a run of full weights
there.

The numbers count terms by the formulas of the rules alone; a term whose inner product vanishes
has a vanishing output, which is proved in `Canon.Lemmas.BorderedKnot.CrossingTransfer`.

## Main results

* `BorderedKnot.CrossingLocal.count_one`, `BorderedKnot.CrossingLocal.count_one_remove`,
  `BorderedKnot.CrossingLocal.count_one_remove_both`: one input.
* `BorderedKnot.CrossingLocal.count_two`, `BorderedKnot.CrossingLocal.count_two_remove_first`,
  `BorderedKnot.CrossingLocal.count_two_remove_second`: two inputs.
* `BorderedKnot.CrossingLocal.count_three`: three inputs.
-/

namespace BorderedKnot.CrossingLocal

open SliceState Corner

/-- The possible gaps between close windows, by the memberships of the middle interval. -/
def Step (x y : Window) : Prop :=
  (x.mid = 0 ∧ y.mid = 0 ∧ gapI x y = 0 ∧ gapJ x y = 0) ∨
  (x.mid = 0 ∧ y.mid = 1 ∧
    ((gapI x y = -1 ∧ gapJ x y = 0) ∨ (gapI x y = 0 ∧ gapJ x y = 1))) ∨
  (x.mid = 1 ∧ y.mid = 0 ∧
    ((gapI x y = 1 ∧ gapJ x y = 0) ∨ (gapI x y = 0 ∧ gapJ x y = -1))) ∨
  (x.mid = 1 ∧ y.mid = 1 ∧ ((gapI x y = 0 ∧ gapJ x y = 0) ∨ (gapI x y = 1 ∧ gapJ x y = 1) ∨
    (gapI x y = -1 ∧ gapJ x y = -1)))

/-- Close windows differ by one of the possible steps. -/
theorem step_of_admissible {x y : Window} {p q : ℤ} (hx : Bits x) (hy : Bits y)
    (h : Admissible x y p q) : Step x y := by
  simp only [Step, Bits, Admissible, Balanced, Window.Far, Window.atWest,
    Window.atMid, Window.beyond, gapI, gapJ] at *
  grind (splits := 40) only

/-- The gaps at the left position add up. -/
theorem gapI_add (x z y : Window) : gapI x y = gapI x z + gapI z y := by simp [gapI]

/-- The gaps at the right position add up. -/
theorem gapJ_add (x z y : Window) : gapJ x y = gapJ x z + gapJ z y := by simp [gapJ]

/-- A raised weight at the left position, for the generator of that position. -/
def riseI (b : Bool) : ℤ := if b then 2 else 0
/-- A raised weight at the right position, for the generator of that position. -/
def riseJ (b : Bool) : ℤ := if b then 0 else 2

/-- A state passed on the way sends a run to the left border of the window. -/
def DipsWest (x z y : Window) : Prop := z.atWest < x.atWest ∨ z.atWest < y.atWest
/-- A state passed on the way sends a run to the right border of the window. -/
def DipsEast (x z y : Window) : Prop := x.beyond < z.beyond ∨ y.beyond < z.beyond

/-- The relation of one input, with the exterior generators kept. -/
theorem count_one {X Y : Corner} {x y : Window} {p q : ℤ} (hy : Bits y)
    (hX : FitsWindow X x) (hY : FitsWindow Y y) (h : Admissible x y p q) :
    (count (NoInput X ∧ OneInput .south Y x y p q) +
      count (Y = .south ∧ OneInput X .west x y p q) +
      count (Y = .south ∧ OneInput X .east x y p q)) % 2 = 0 ∨
      Dead X Y x y p q False False := by
  classical
  cases X <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The relation of one input, with the exterior generator at one position of the crossing
removed; `b` says whether it is the left one. -/
theorem count_one_remove (b : Bool) {X Y : Corner} {x y : Window} {p q : ℤ}
    (hy : Bits y) (hX : FitsWindow X x) (hY : FitsWindow Y y) (h : Admissible x y p q) :
    (count (OneInput X Y x y p q) + count (OneInput X Y x y (p + riseI b) (q + riseJ b)) +
      count (NoInput X ∧ Removing b Y x y (p + riseI b) (q + riseJ b)) +
      count (X = .south ∧ Y = .south ∧ Removing b .west x y (p + riseI b) (q + riseJ b)) +
      count (X = .south ∧ Y = .south ∧ Removing b .east x y (p + riseI b) (q + riseJ b))) % 2 = 0 ∨
      Dead X Y x y (p + riseI b) (q + riseJ b) False False := by
  classical
  cases b <;> cases X <;> cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The relation of one input, with both exterior generators at the crossing removed. -/
theorem count_one_remove_both {Y : Corner} {x y : Window} {p q : ℤ} (hY : FitsWindow Y y) :
    (count (Removing true Y x y (p + 2) q) + count (Removing true Y x y (p + 2) (q + 2)) +
      count (Removing false Y x y p (q + 2)) +
      count (Removing false Y x y (p + 2) (q + 2))) % 2 = 0 ∨
      Dead .south Y x y (p + 2) (q + 2) False False := by
  classical
  cases Y <;>
    simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

-- A case analysis over the windows and corners.
set_option maxHeartbeats 400000 in
/-- The relation of two inputs, with the exterior generators kept. -/
theorem count_two {X Y : Corner} {x z y : Window} {p q r s : ℤ} {L R : Prop}
    (hx : Bits x) (hz : Bits z) (hy : Bits y) (hX : FitsWindow X x) (hY : FitsWindow Y y)
    (h : Admissible x z p q) (h' : Admissible z y r s)
    (hL : DipsWest x z y → L) (hR : DipsEast x z y → R) :
    (count (OneInput X Y x y (p + r) (q + s)) +
      count (OneInput X .north x z p q ∧ OneInput .north Y z y r s) +
      count (OneInput X .south x z p q ∧ OneInput .south Y z y r s) +
      count (OneInput X .west x z p q ∧ OneInput .west Y z y r s) +
      count (OneInput X .east x z p q ∧ OneInput .east Y z y r s) +
      count (Y = .south ∧ TwoInput X .west x z y p q r s) +
      count (Y = .south ∧ TwoInput X .east x z y p q r s) +
      count (NoInput X ∧ TwoInput .south Y x z y p q r s)) % 2 = 0 ∨
      Dead X Y x y (p + r) (q + s) L R := by
  classical
  have e1 := gapI_add x z y
  have e2 := gapJ_add x z y
  rcases step_of_admissible hx hz h with ⟨ma, mb, a, b⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ |
    ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ <;>
  rcases step_of_admissible hz hy h' with ⟨mc, md, c, d⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ |
    ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩⟩ <;>
  (try omega) <;>
  cases X <;> (try simp [FitsWindow, ma] at hX) <;>
  cases Y <;> (try simp [FitsWindow, md] at hY) <;>
  simp only [OneInput, TwoInput, Differ, Borderline, Initial, FitsWindow, e1, e2, a, b, c,
    d] <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

-- A case analysis over the windows and corners.
set_option maxHeartbeats 400000 in
/-- The relation of two inputs, with an exterior generator of the first input at the crossing
removed; `v` says whether it is the left one. -/
theorem count_two_remove_first (v : Bool) {X Y : Corner} {x z y : Window} {p q r s : ℤ}
    {L R : Prop}
    (hx : Bits x) (hz : Bits z) (hy : Bits y) (hX : FitsWindow X x) (hY : FitsWindow Y y)
    (h : Admissible x z p q) (h' : Admissible z y r s)
    (hL : DipsWest x z y → L) (hR : DipsEast x z y → R) :
    (count (TwoInput X Y x z y p q r s) +
      count (TwoInput X Y x z y (p + riseI v) (q + riseJ v) r s) +
      count (X = .south ∧ Removing v Y x y (p + r + riseI v) (q + s + riseJ v)) +
      count (X = .south ∧ Removing v .north x z (p + riseI v) (q + riseJ v) ∧
        OneInput .north Y z y r s) +
      count (X = .south ∧ Removing v .west x z (p + riseI v) (q + riseJ v) ∧
        OneInput .west Y z y r s) +
      count (X = .south ∧ Removing v .east x z (p + riseI v) (q + riseJ v) ∧
        OneInput .east Y z y r s)) % 2 = 0 ∨
      Dead X Y x y (p + r + riseI v) (q + s + riseJ v) L R := by
  classical
  have e1 := gapI_add x z y
  have e2 := gapJ_add x z y
  cases X <;> (try (simp [TwoInput, count]; done))
  rcases step_of_admissible hx hz h with ⟨ma, mb, a, b⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ |
    ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ <;>
  simp [FitsWindow, ma] at hX <;>
  rcases step_of_admissible hz hy h' with ⟨mc, md, c, d⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ |
    ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩⟩ <;>
  (try omega) <;>
  cases Y <;> (try simp [FitsWindow, md] at hY) <;> cases v <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, FitsWindow, e1, e2, a, b, c,
    d] <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

-- A case analysis over the windows and corners.
set_option maxHeartbeats 400000 in
/-- The relation of two inputs, with an exterior generator of the second input at the crossing
removed; `v` says whether it is the left one. -/
theorem count_two_remove_second (v : Bool) {X Y : Corner} {x z y : Window} {p q r s : ℤ}
    {L R : Prop}
    (hx : Bits x) (hz : Bits z) (hy : Bits y) (hX : FitsWindow X x) (hY : FitsWindow Y y)
    (h : Admissible x z p q) (h' : Admissible z y r s)
    (hL : DipsWest x z y → L) :
    (count (TwoInput X Y x z y p q r s) +
      count (TwoInput X Y x z y p q (r + riseI v) (s + riseJ v)) +
      count (X = .south ∧ Removing v Y x y (p + r + riseI v) (q + s + riseJ v)) +
      count (X = .south ∧ OneInput .south .south x z p q ∧
        Removing v Y z y (r + riseI v) (s + riseJ v))) % 2 = 0 ∨
      Dead X Y x y (p + r + riseI v) (q + s + riseJ v) L R := by
  classical
  have e1 := gapI_add x z y
  have e2 := gapJ_add x z y
  cases X <;> (try (simp [TwoInput, count]; done))
  rcases step_of_admissible hx hz h with ⟨ma, mb, a, b⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ |
    ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ <;>
  simp [FitsWindow, ma] at hX <;>
  rcases step_of_admissible hz hy h' with ⟨mc, md, c, d⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ |
    ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩⟩ <;>
  (try omega) <;>
  cases Y <;> (try simp [FitsWindow, md] at hY) <;> cases v <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, FitsWindow, e1, e2, a, b, c,
    d] <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

-- A case analysis over the windows and corners.
set_option maxHeartbeats 800000 in
/-- The relation of three inputs. -/
theorem count_three {Y : Corner} {x z w y : Window} {p q r s t u : ℤ} {L R : Prop}
    (hx : Bits x) (hz : Bits z) (hw : Bits w) (hy : Bits y) (hX : FitsWindow .south x)
    (hY : FitsWindow Y y)
    (h : Admissible x z p q) (h' : Admissible z w r s) (h'' : Admissible w y t u)
    (hL : DipsWest x z y ∨ DipsWest x w y → L) (hR : DipsEast x z y ∨ DipsEast x w y → R) :
    (count (OneInput .south .south x z p q ∧ TwoInput .south Y z w y r s t u) +
      count (TwoInput .south .north x z w p q r s ∧ OneInput .north Y w y t u) +
      count (TwoInput .south .west x z w p q r s ∧ OneInput .west Y w y t u) +
      count (TwoInput .south .east x z w p q r s ∧ OneInput .east Y w y t u) +
      count (TwoInput .south Y x w y (p + r) (q + s) t u) +
      count (TwoInput .south Y x z y p q (r + t) (s + u))) % 2 = 0 ∨
      Dead .south Y x y (p + r + t) (q + s + u) L R := by
  classical
  have e1 := gapI_add x z w
  have e2 := gapJ_add x z w
  have e3 := gapI_add z w y
  have e4 := gapJ_add z w y
  rcases step_of_admissible hx hz h with ⟨ma, mb, a, b⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ |
    ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨ma, mb, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ <;>
  simp [FitsWindow, ma] at hX <;>
  rcases step_of_admissible hz hw h' with ⟨mc, md, c, d⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ |
    ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨mc, md, ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩⟩ <;>
  (try omega) <;>
  rcases step_of_admissible hw hy h'' with ⟨me, mf, e, f⟩ | ⟨me, mf, ⟨e, f⟩ | ⟨e, f⟩⟩ |
    ⟨me, mf, ⟨e, f⟩ | ⟨e, f⟩⟩ | ⟨me, mf, ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩⟩ <;>
  (try omega) <;>
  cases Y <;> (try simp [FitsWindow, mf] at hY) <;>
  simp only [OneInput, TwoInput, Differ, Borderline, Initial, FitsWindow, e1, e2, e3, e4, a, b, c,
    d, e, f] <;>
  simp only [OneInput, Removing, TwoInput, Differ, Borderline, Initial, NoInput, count, Dead,
      riseI, riseJ, DipsWest, DipsEast, Bits, FitsWindow, Admissible, Balanced, outI, outJ,
      shiftI, shiftJ, leftWindow, reduceCtorEq, Bool.false_eq_true, if_true, if_false,
      Window.Killed, Window.Far, Window.atWest, Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

end BorderedKnot.CrossingLocal
