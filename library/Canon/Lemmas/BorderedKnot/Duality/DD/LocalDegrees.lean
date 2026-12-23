/-
The gradings of matrices of a window, by finite computations.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.LocalModel

/-!
# Gradings in a window

The refined gradings, four times, and the Maslov gradings of the generators of a word of
crossings are computed in a window, and so is whether the terms of a matrix have a degree and
balance on the arcs of the word.

This file contains auxiliary definitions only.

## Main definitions

* `BorderedKnot.DDWindow.gradeBelow`, `BorderedKnot.DDWindow.maslovOf`: gradings of generators.
* `BorderedKnot.DDWindow.isGradedTab`: the degree of a matrix.
-/

namespace BorderedKnot.DDWindow

/-- The sign of a crossing's gradings. -/
def kindSign (p : Bool) : ℤ := if p then 1 else -1

/-- The sign of a point. -/
def pointSign (up : List Bool) (t : ℕ) : ℤ := if genAt up t then -1 else 1

/-- Four times the refined grading of a corner at the point `t` below its crossing. -/
def cornerGrade (up : List Bool) (c t : ℕ) (q : Corner) : ℤ :=
  if t = c then pointSign up c * q.grading.1
  else if t = c + 1 then pointSign up (c + 1) * q.grading.2 else 0

/-- Four times the refined grading of a generator at the point `t` below the word. -/
def gradeBelow (w : ℕ) (up : List Bool) : List Cross → List Corner → ℕ → ℤ
  | x :: st, q :: qs, t =>
    kindSign x.1 * cornerGrade (upBelowAll w (x :: st) up) x.2 t q +
      gradeBelow w up st qs (swapAt x.2 t)
  | _, _, _ => 0

/-- The Maslov grading of a generator. -/
def maslovOf (w : ℕ) (up : List Bool) : List Cross → List Corner → ℤ
  | x :: st, q :: qs =>
    kindSign x.1 * q.maslov
        ((Finset.range (w + 1)).filter fun t => genAt (upBelowAll w (x :: st) up) t) x.2 +
      maslovOf w up st qs
  | _, _ => 0

/-- The point above the word that the point `t` below it runs to. -/
def topPoint : List Cross → ℕ → ℕ
  | [], t => t
  | x :: st, t => topPoint st (swapAt x.2 t)

/-- The Maslov grading of an element with data. -/
def maslovData (w : ℕ) (up : List Bool) (T : List ℕ) (J : List Bool) : ℤ :=
  ((List.range w).map fun s => (if genAt J (s + 1) then 1 else 0) -
    if genAt up (s + 1) then (wtAt T (s + 1) : ℤ) else 0).sum

/-- Whether the terms of a matrix from the generators `G` of the word `st` to `H` of `st'` have
the degree `e`, their Maslov gradings raised by `g₀` and `h₀`, and balance on the arcs. -/
def isGradedTab (w : ℕ) (up : List Bool) (st st' : List Cross) (g₀ h₀ e : ℤ) (G H : List Gen)
    (X : Tab) : Bool :=
  let upA := upBelowAll w st up
  (List.range G.length).all fun i => (rowAt X i).all fun t =>
    let g := (genNum G i).corners
    let h := (genNum H t.1).corners
    decide (maslovData w upA t.2.wt t.2.gens + (maslovOf w up st' h + h₀) =
      maslovOf w up st g + g₀ - maslovData w (up.map fun b => !b) t.2.wt' t.2.gens' + e) &&
    (List.range w).all fun s => decide
      (gradeBelow w up st g (s + 1) +
          2 * pointSign up (topPoint st (s + 1)) * (wtAt t.2.wt' (topPoint st (s + 1)) : ℤ) =
        gradeBelow w up st' h (s + 1) + 2 * pointSign upA (s + 1) * (wtAt t.2.wt (s + 1) : ℤ))

end BorderedKnot.DDWindow
