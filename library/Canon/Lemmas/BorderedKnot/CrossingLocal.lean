/-
The local rules of the bimodule of a positive crossing of a bordered knot diagram.
-/
import Canon.BorderedKnot.Crossing
import Canon.Lemmas.BorderedKnot.CrossingWindow
import Mathlib.Tactic.Ring

/-!
# Local rules at a positive crossing

The operations of the bimodule of a positive crossing depend only on the windows of the states
and on the doubled weights at the two positions of the crossing.  This file records the rules in
that local form, in closed formulas: one input between corners other than the south one follows
the initial rule (the type of the start is fixed by the weight difference and the type of the
end); an exterior generator is removed along weight differences of at most two; two inputs from
the south corner follow the initial inequality together with four borderline types.

A term is counted by `count`, which is `1` if it is present.
-/

namespace BorderedKnot.CrossingLocal

open SliceState

/-- The windows that a corner can have as right state. -/
def FitsWindow : Corner → Window → Prop
  | .north, w => w.mid = 1
  | .south, w => w.mid = 0
  | .west, w => w.mid = 0 ∧ w.west = 1
  | .east, w => w.mid = 0 ∧ w.east = 1

/-- The window of the left state of a corner with right state `w`. -/
def leftWindow : Corner → Window → Window
  | .north, w => w
  | .south, w => w
  | .west, w => ⟨0, 1, w.east, w.above⟩
  | .east, w => ⟨w.west, 1, 0, w.above - 1⟩

/-- The shift of a corner in the weight at the left position, doubled and up to a constant. -/
def shiftI : Corner → ℤ
  | .north => 1
  | .west => 1
  | .east => 0
  | .south => 0

/-- The shift of a corner in the weight at the right position, doubled and up to a constant. -/
def shiftJ : Corner → ℤ
  | .north => 1
  | .east => 1
  | .west => 0
  | .south => 0

/-- The shifts are the halves of the refined grading, raised by one half. -/
theorem shift_eq_grading (q : Corner) :
    q.grading.1 = 2 * shiftI q - 1 ∧ q.grading.2 = 2 * shiftJ q - 1 := by
  cases q <;> simp [Corner.grading, shiftI, shiftJ]

/-- The windows are those of states: memberships are `0` or `1`. -/
def Bits (w : Window) : Prop :=
  0 ≤ w.west ∧ w.west ≤ 1 ∧ 0 ≤ w.mid ∧ w.mid ≤ 1 ∧ 0 ≤ w.east ∧ w.east ≤ 1

/-- The difference of the counts at the left position. -/
def gapI (x y : Window) : ℤ := x.atMid - y.atMid

/-- The difference of the counts at the right position. -/
def gapJ (x y : Window) : ℤ := x.above - y.above

/-- The doubled weights `p`, `q` at the crossing are at least the gaps and congruent to them. -/
def Balanced (x y : Window) (p q : ℤ) : Prop :=
  (gapI x y ≤ p ∧ -gapI x y ≤ p ∧ (p - gapI x y) % 2 = 0) ∧
    (gapJ x y ≤ q ∧ -gapJ x y ≤ q ∧ (q - gapJ x y) % 2 = 0)

/-- The doubled weights `p`, `q` at the crossing are possible for an element from `x` to `y`. -/
def Admissible (x y : Window) (p q : ℤ) : Prop :=
  ¬ Window.Far x y ∧ Balanced x y p q

/-- The start corner of the one-input rule, from the gaps, the weights and the end corner. -/
def Initial (di dj p q : ℤ) : Corner → Corner → Prop
  | .north, .north => (di = 0 ∧ dj = 0) ∨ (di = 1 ∧ dj = 1) ∨ (di = -1 ∧ dj = -1)
  | .north, .west => ((di = -1 ∧ dj = 0) ∨ (di = 0 ∧ dj = 1)) ∧ q < p
  | .north, .east => ((di = -1 ∧ dj = 0) ∨ (di = 0 ∧ dj = 1)) ∧ p ≤ q
  | .west, .north => (di = 1 ∧ dj = 0) ∨ (di = 0 ∧ dj = -1)
  | .east, .north => (di = 1 ∧ dj = 0) ∨ (di = 0 ∧ dj = -1)
  | .west, .west => di = 0 ∧ dj = 0 ∧ q ≤ p
  | .east, .west => di = 0 ∧ dj = 0 ∧ q < p
  | .west, .east => di = 0 ∧ dj = 0 ∧ p < q
  | .east, .east => di = 0 ∧ dj = 0 ∧ p ≤ q
  | _, _ => False

/-- A term with one input and no exterior generator removed. -/
def OneInput (X Y : Corner) (x y : Window) (p q : ℤ) : Prop :=
  FitsWindow Y y ∧ (Initial (gapI x y) (gapJ x y) p q Y X ∨
    (X = .south ∧ Y = .south ∧ gapI x y = 0 ∧ gapJ x y = 0 ∧ p = q))

/-- A term from the south corner with one input that removes the exterior generator at the left
(`atLeft = true`) or right position; `p`, `q` count it as a full weight. -/
def Removing (atLeft : Bool) (Y : Corner) (x y : Window) (p q : ℤ) : Prop :=
  FitsWindow Y y ∧
    match atLeft, Y with
    | true, .east => gapI x y = 0 ∧ gapJ x y = 0 ∧ p - q = 2
    | true, .west => gapI x y = 0 ∧ gapJ x y = 0 ∧ p - q = 0
    | false, .east => gapI x y = 0 ∧ gapJ x y = 0 ∧ p - q = 0
    | false, .west => gapI x y = 0 ∧ gapJ x y = 0 ∧ p - q = -2
    | true, .north => ((gapI x y = -1 ∧ gapJ x y = 0) ∨ (gapI x y = 0 ∧ gapJ x y = 1)) ∧ p - q = 1
    | false, .north =>
      ((gapI x y = -1 ∧ gapJ x y = 0) ∨ (gapI x y = 0 ∧ gapJ x y = 1)) ∧ p - q = -1
    | _, .south => False

/-- The four borderline types with two inputs. -/
def Borderline (di₁ dj₁ p₁ q₁ di₂ dj₂ p₂ q₂ : ℤ) : Corner → Prop
  | .east => di₁ = -1 ∧ dj₁ = 0 ∧ p₁ = 1 ∧ q₁ = 0 ∧ p₂ = 0 ∧ di₂ = 0 ∧ dj₂ = -1
  | .west => di₁ = 0 ∧ dj₁ = 1 ∧ p₁ = 0 ∧ q₁ = 1 ∧ q₂ = 0 ∧ di₂ = 1 ∧ dj₂ = 0
  | .north => (di₁ = -1 ∧ dj₁ = 0 ∧ p₁ = 1 ∧ q₁ = 0 ∧ p₂ = 0 ∧ di₂ = 0 ∧ dj₂ = 0 ∧ 2 ≤ q₂) ∨
    (di₁ = 0 ∧ dj₁ = 1 ∧ p₁ = 0 ∧ q₁ = 1 ∧ q₂ = 0 ∧ di₂ = 0 ∧ dj₂ = 0 ∧ 2 ≤ p₂)
  | .south => False

/-- The two ways of bracketing two inputs start in different corners, one west and one east,
when the inner corner is `u`. -/
def Differ (di₁ dj₁ p₁ q₁ di₂ dj₂ p₂ q₂ : ℤ) (u Y : Corner) : Prop :=
  Initial di₂ dj₂ p₂ q₂ Y u ∧
    ((Initial di₁ dj₁ p₁ q₁ u .west ∧
        Initial (di₁ + di₂) (dj₁ + dj₂) (p₁ + p₂) (q₁ + q₂) Y .east) ∨
      (Initial di₁ dj₁ p₁ q₁ u .east ∧
        Initial (di₁ + di₂) (dj₁ + dj₂) (p₁ + p₂) (q₁ + q₂) Y .west))

/-- A term with two inputs. -/
def TwoInput (X Y : Corner) (x z y : Window) (p₁ q₁ p₂ q₂ : ℤ) : Prop :=
  X = .south ∧ FitsWindow Y y ∧
    (Borderline (gapI x z) (gapJ x z) p₁ q₁ (gapI z y) (gapJ z y) p₂ q₂ Y ∨
      Differ (gapI x z) (gapJ x z) p₁ q₁ (gapI z y) (gapJ z y) p₂ q₂ .north Y ∨
      Differ (gapI x z) (gapJ x z) p₁ q₁ (gapI z y) (gapJ z y) p₂ q₂ .west Y ∨
      Differ (gapI x z) (gapJ x z) p₁ q₁ (gapI z y) (gapJ z y) p₂ q₂ .east Y)

/-- The term without inputs goes from west and east to south. -/
def NoInput (X : Corner) : Prop := X = .west ∨ X = .east

open Classical in
/-- `1` for a term that is present, `0` otherwise. -/
noncomputable def count (p : Prop) : ℤ := if p then 1 else 0

/-- The weight at the left position of the output, from the total weights of the inputs. -/
def outI (X Y : Corner) (q : ℤ) : ℤ := q + shiftI X - shiftI Y

/-- The weight at the right position of the output, from the total weights of the inputs. -/
def outJ (X Y : Corner) (p : ℤ) : ℤ := p + shiftJ X - shiftJ Y

/-- The output of a term is zero for reasons visible in the window. -/
def Dead (X Y : Corner) (x y : Window) (p q : ℤ) (L R : Prop) : Prop :=
  (leftWindow X x).Killed (leftWindow Y y) (outI X Y q) (outJ X Y p) L R

end BorderedKnot.CrossingLocal
