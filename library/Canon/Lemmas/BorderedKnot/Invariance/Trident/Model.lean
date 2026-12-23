/-
A crossing below a maximum next to it, by finite computations in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.LocalModel

/-!
# A trident in a window

A maximum with a crossing of one of its ends and the strand next to it below it is seen in a window
of three points: the maximum at the first two points and the crossing at the last two, or the other
way round.  The operations without input and on a letter of the strand, the bijection between the
generators of the two sides and the perturbation of it are computed on this data, so that the
equation of an isomorphism between the two sides can be decided.

This file contains auxiliary definitions only.

## Main definitions

* `BorderedKnot.TridentWindow.noInput`, `BorderedKnot.TridentWindow.onLetter`: the operations.
* `BorderedKnot.TridentWindow.defectNone`, `BorderedKnot.TridentWindow.defectLetter`: the defect
  of the isomorphism.
-/

namespace BorderedKnot.TridentWindow

open DDWindow

/-- A generator in the window: the corner of the crossing and the state between the two rows. -/
abbrev Code : Type := Corner × List Bool

/-- The terms of an element in the window: weights and exterior generators. -/
abbrev Terms : Type := List (List ℕ × List Bool)

/-- The left point of the crossing; the maximum is on the left when `low`. -/
def crossPos (low : Bool) : ℕ := if low then 2 else 1

/-- The left end of the maximum. -/
def maxPos (low : Bool) : ℕ := if low then 1 else 2

/-- The point of the strand between the two rows. -/
def strandPos (low : Bool) : ℕ := if low then 3 else 1

/-- The upward points between the two rows; `u` for the left end of the maximum, `s` for the
strand. -/
def upMid (low u s : Bool) : List Bool := if low then [u, !u, s] else [s, u, !u]

/-- The upward points below the two rows. -/
def upOut (u s : Bool) : List Bool := [u, s, !u]

/-- The two intervals of the state above next to the strand. -/
def aboveBits (low : Bool) (y : List Bool) : List Bool :=
  if low then [bit y 0 || bit y 2, bit y 3] else [bit y 0, bit y 1 || bit y 3]

/-- Whether a state between the rows is allowed below the maximum. -/
def allowed (low : Bool) (y : List Bool) : Bool :=
  bit y (maxPos low) && !(bit y (maxPos low - 1) && bit y (maxPos low + 1))

/-- The states between the rows. -/
def midStates (low : Bool) : List (List Bool) := (allBits 4).filter (allowed low)

/-- The generators. -/
def codes (low : Bool) : List Code :=
  (midStates low).flatMap fun y =>
    (([Corner.north, .south, .west, .east].filter (fits (crossPos low) y)).map fun q => (q, y))

/-- The state below a generator. -/
def bottom (low : Bool) (g : Code) : List Bool := lowerBits 3 (crossPos low) g.2 g.1

/-- The corner on the other side. -/
def partnerCorner : Corner → Corner
  | .north => .east
  | .south => .west
  | .west => .north
  | .east => .south

/-- The generator on the other side with the same states. -/
def partner (g : Code) : Code :=
  let z := bottom false g
  let y := match partnerCorner g.1 with
    | .east => [bit z 0, bit z 1, false, true]
    | .west => [bit z 0, true, false, bit z 3]
    | _ => z
  (partnerCorner g.1, y)

/-- The terms that are pure between two states. -/
def pureTerms (up x y : List Bool) (l : Terms) : Terms :=
  l.filter fun t => isPure 3 up x y t.1 t.2

/-- The differential of the maximum. -/
def turn (low u s : Bool) (y z : List Bool) : Terms :=
  pureTerms (upMid low u s) y z <|
    if y = z then
      [((List.range 3).map fun r =>
          if r + 1 = maxPos low ∨ r + 1 = maxPos low + 1 then 2 else 0,
        (List.range 3).map fun r => decide (r + 1 = maxPos low + (if u then 0 else 1)))]
    else if aboveBits low y = aboveBits low z then
      [((List.range 3).map fun r =>
          if r + 1 = maxPos low ∨ r + 1 = maxPos low + 1 then 1 else 0, noGens 3)]
    else []

/-- A letter of the strand of weight `v`, exterior for `b`, between the states `x`, `x'` above,
pushed through the maximum. -/
def push (low u s : Bool) (v : ℕ) (b : Bool) (x x' : List Bool) (y z : List Bool) : Terms :=
  pureTerms (upMid low u s) y z <|
    if aboveBits low y = x ∧ aboveBits low z = x' then
      [(single 3 (strandPos low) v,
        (List.range 3).map fun r => b && decide (r + 1 = strandPos low))]
    else []

/-- The crossing on one term. -/
def crossed (p low : Bool) (g g' : Code) (l : Terms) : Terms :=
  l.flatMap fun t =>
    if p then oneInput 3 (crossPos low) g.1 g'.1 t.1 t.2
    else oneInput 3 (crossPos low) g'.1 g.1 t.1 t.2

/-- The crossing on two consecutive terms. -/
def crossedPair (p low : Bool) (g g' : Code) (l l' : Terms) : Terms :=
  l.flatMap fun t => l'.flatMap fun t' =>
    if p then twoInputs 3 (crossPos low) g.1 g'.1 t.1 t.2 t'.1 t'.2
    else twoInputs 3 (crossPos low) g'.1 g.1 t'.1 t'.2 t.1 t.2

/-- The operations without input. -/
def noInput (p low u s : Bool) (g g' : Code) : Terms :=
  pureTerms (upOut u s) (bottom low g) (bottom low g') <|
    (if g.2 = g'.2 then
      (crossNone 3 (p, crossPos low) g.1 g'.1).map fun d => (d.wt, d.gens) else []) ++
    crossed p low g g' (turn low u s g.2 g'.2) ++
    (midStates low).flatMap fun z =>
      crossedPair p low g g' (turn low u s g.2 z) (turn low u s z g'.2)

/-- The operations on a letter of the strand. -/
def onLetter (p low u s : Bool) (v : ℕ) (b : Bool) (g g' : Code) : Terms :=
  let x := aboveBits low g.2
  let x' := aboveBits low g'.2
  pureTerms (upOut u s) (bottom low g) (bottom low g') <|
    crossed p low g g' (push low u s v b x x' g.2 g'.2) ++
    ((midStates low).flatMap fun z =>
      crossedPair p low g g' (push low u s v b x x' g.2 z) (turn low u s z g'.2)) ++
    (midStates low).flatMap fun z =>
      crossedPair p low g g' (turn low u s g.2 z) (push low u s v b x x' z g'.2)

/-- The first corner of the perturbation. -/
def sourceCorner (p u : Bool) : Corner :=
  if p then (if u then .north else .south) else (if u then .east else .west)

/-- The last corner of the perturbation. -/
def targetCorner (p u : Bool) : Corner :=
  if p then (if u then .east else .west) else (if u then .north else .south)

/-- The weights of the perturbation. -/
def hWeights (u : Bool) : List ℕ := if u then [2, 0, 1] else [1, 0, 2]

/-- The exterior generators of the perturbation. -/
def hGens (u : Bool) : List Bool := [u, false, !u]

/-- The perturbation. -/
def perturb (p u s : Bool) (g g' : Code) : Terms :=
  pureTerms (upOut u s) (bottom false g) (bottom false g') <|
    if g.1 = sourceCorner p u ∧ g'.1 = targetCorner p u ∧
        aboveBits false g.2 = aboveBits false g'.2 then
      [(hWeights u, hGens u)]
    else []

/-- Products of terms. -/
def mulTerms (l l' : Terms) : Terms :=
  l.flatMap fun t => l'.flatMap fun t' =>
    if disjointGens 3 t.2 t'.2 then [(addWt 3 t.1 t'.1, unionGens 3 t.2 t'.2)] else []

/-- The derivatives of terms. -/
def diffTerms (l : Terms) : Terms :=
  l.flatMap fun t => (List.range 3).flatMap fun r =>
    if genAt t.2 (r + 1) then
      [(t.1, (List.range 3).map fun j => decide (j ≠ r) && genAt t.2 (j + 1))]
    else []

/-- The defect of the isomorphism without input. -/
def defectNone (p u s : Bool) (g g' : Code) : Terms :=
  pureTerms (upOut u s) (bottom false g) (bottom false g') <|
    noInput p false u s g g' ++ noInput (!p) true u s (partner g) (partner g') ++
    ((codes false).flatMap fun z =>
      mulTerms (noInput p false u s g z) (perturb p u s z g')) ++
    ((codes false).flatMap fun z =>
      mulTerms (perturb p u s g z) (noInput (!p) true u s (partner z) (partner g'))) ++
    diffTerms (perturb p u s g g')

/-- The defect of the isomorphism on a letter of the strand. -/
def defectLetter (p u s : Bool) (v : ℕ) (b : Bool) (g g' : Code) : Terms :=
  pureTerms (upOut u s) (bottom false g) (bottom false g') <|
    onLetter p false u s v b g g' ++ onLetter (!p) true u s v b (partner g) (partner g') ++
    ((codes false).flatMap fun z =>
      mulTerms (onLetter p false u s v b g z) (perturb p u s z g')) ++
    (codes false).flatMap fun z =>
      mulTerms (perturb p u s g z) (onLetter (!p) true u s v b (partner z) (partner g'))

/-- Whether every term occurs an even number of times. -/
def isEven (l : Terms) : Bool := l.all fun t => decide (l.count t % 2 = 0)

end BorderedKnot.TridentWindow
