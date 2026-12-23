import Canon.Lemmas.Quantum.Wire.Layered

/-!
# The tableau of a machine with stacks, as a straight-line program

A machine with finitely many states and stacks whose step reads and replaces the top `B` letters
of every stack is simulated by a list of assignments of `Quantum.Wire.assignOps`: each assignment
writes, on a fresh wire, an exclusive or of conjunctions of at most two earlier wires.

The wires are laid out in rows, one for each moment of time. The row of the moment `t` holds

* the state, one wire for each state (`stateWire`);
* the stacks: `H` cells for each stack, the top of the stack in the first cell, and in each cell
  one wire for each letter, none of which holds `true` in an empty cell (`cellWire`);
* for each of the top `B` cells of each stack, a flag that tells whether the cell is empty
  (`flagWire`);
* a chain of families of wires (`chainWire`): the family of the level `0` repeats the state, and
  the family of the level `q + 1` has one wire for each pair of a wire of the level `q` and a
  content, empty or a letter, of the `q`-th of the top cells. The last level has one wire for
  each window, that is, for each state together with the contents of the top `B` cells of all
  stacks (`winWire`); exactly one of them holds `true`.

The machine is given by two tables: `ns w` is the state after a step from the window `w`, and
`rep w k` is the list of letters that replaces the top `B` letters of the stack `k`. The row of
the next moment is computed from the wires of the windows and the cells (`stateAssign`,
`cellAssign`).

This file holds the layout and the assignments `Complexity.Tableau.Layout.assigns`. Their form
(increasing targets, at most two control wires in each term) is in
`Canon.Lemmas.Complexity.Tableau.Form`, and their meaning in
`Canon.Lemmas.Complexity.Tableau.Correct`.
-/

namespace Complexity

namespace Tableau

/-- The shape of a tableau: the number `nS` of states, the number `κ` of stacks, the number `A`
of letters, the depth `B` of the windows, the number `H` of cells of each stack, and the first
wire `base`. -/
structure Layout where
  /-- The number of states. -/
  nS : ℕ
  /-- The number of stacks. -/
  κ : ℕ
  /-- The number of letters. -/
  A : ℕ
  /-- The number of cells at the top of each stack that a step reads and replaces. -/
  B : ℕ
  /-- The number of cells of each stack. -/
  H : ℕ
  /-- The first wire of the tableau. -/
  base : ℕ

namespace Layout

variable (L : Layout)

/-- The number of wires of the level `q` of the chain: one for each state and each choice of the
contents of the first `q` of the top cells. -/
def levelSize (q : ℕ) : ℕ :=
  L.nS * (L.A + 1) ^ q

/-- The place of the level `q` of the chain among the wires of the chain. -/
def levelStart : ℕ → ℕ
  | 0 => 0
  | q + 1 => levelStart q + L.levelSize q

/-- The number of windows. -/
def nW : ℕ :=
  L.levelSize (L.κ * L.B)

/-- The number of wires of a row that hold the state and the cells. -/
def mainSize : ℕ :=
  L.nS + L.κ * L.H * L.A

/-- The number of wires of a row. -/
def rowSize : ℕ :=
  L.mainSize + L.κ * L.B + L.levelStart (L.κ * L.B + 1)

/-- The first wire of the row of the moment `t`. -/
def rowStart (t : ℕ) : ℕ :=
  L.base + t * L.rowSize

/-- The wire that tells whether the state at the moment `t` is `σ`. -/
def stateWire (t σ : ℕ) : ℕ :=
  L.rowStart t + σ

/-- The wire that tells whether the cell `i` of the stack `k` holds the letter `a` at the moment
`t`. -/
def cellWire (t k i a : ℕ) : ℕ :=
  L.rowStart t + L.nS + (k * L.H + i) * L.A + a

/-- The wire that tells whether the `p`-th of the top cells is empty at the moment `t`: the cell
`p % B` of the stack `p / B`. -/
def flagWire (t p : ℕ) : ℕ :=
  L.rowStart t + L.mainSize + p

/-- The wire `u` of the level `q` of the chain at the moment `t`. -/
def chainWire (t q u : ℕ) : ℕ :=
  L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart q + u

/-- The wire that tells whether the `p`-th of the top cells has the content `d` at the moment
`t`: the flag for `d = 0`, the wire of the letter `d - 1` otherwise. -/
def digitWire (t p d : ℕ) : ℕ :=
  if d = 0 then L.flagWire t p else L.cellWire t (p / L.B) (p % L.B) (d - 1)

/-- The wire of the window `w` at the moment `t`. -/
def winWire (t w : ℕ) : ℕ :=
  L.chainWire t (L.κ * L.B) w

/-- The assignments of the flags of the moment `t`: the flag of a cell is one plus the sum of the
wires of its letters. -/
def flagAssign (t : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range (L.κ * L.B)).map fun p =>
    (L.flagWire t p, [] :: (List.range L.A).map fun a => [L.cellWire t (p / L.B) (p % L.B) a])

/-- The assignments of the chain of the moment `t`: the level `0` repeats the state, and the
wire `u` of the level `q + 1` is the conjunction of the wire `u % n` of the level `q`, where `n`
is the number of wires of that level, and of the wire that tells whether the `q`-th of the top
cells has the content `u / n`. -/
def chainAssign (t : ℕ) : List (ℕ × List (List ℕ)) :=
  ((List.range L.nS).map fun u => (L.chainWire t 0 u, [[L.stateWire t u]])) ++
    (List.range (L.κ * L.B)).flatMap fun q => (List.range (L.levelSize (q + 1))).map fun u =>
      (L.chainWire t (q + 1) u,
        [[L.chainWire t q (u % L.levelSize q), L.digitWire t q (u / L.levelSize q)]])

/-- The assignments of the state of the moment `t + 1`: the wire of the state `σ` is the sum of
the wires of the windows `w` of the moment `t` with `ns w = σ`. -/
def stateAssign (ns : ℕ → ℕ) (t : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L.nS).map fun σ =>
    (L.stateWire (t + 1) σ,
      (List.range L.nW).flatMap fun w => if ns w = σ then [[L.winWire t w]] else [])

/-- Whether the window `w` has a term in the assignment of the wire of the letter `a` in the
cell `i` of the stack `k`: either the cell receives a letter of the list `rep w k`, and this
letter is `a`, or it receives the letter of a cell of the former stack that exists. -/
def cellCond (rep : ℕ → ℕ → List ℕ) (k i a w : ℕ) : Prop :=
  if i < (rep w k).length then (rep w k)[i]? = some a
  else i + L.B - (rep w k).length < L.H

instance (rep : ℕ → ℕ → List ℕ) (k i a w : ℕ) : Decidable (L.cellCond rep k i a w) := by
  unfold cellCond
  infer_instance

/-- The term of the window `w` in the assignment of the wire of the letter `a` in the cell `i`
of the stack `k` at the moment `t + 1`: the wire of the window alone when the cell receives a
letter of the list `rep w k`, and with the wire of the letter `a` in the cell of the moment `t`
that moves to the cell `i` otherwise. -/
def cellCtl (rep : ℕ → ℕ → List ℕ) (t k i a w : ℕ) : List ℕ :=
  if i < (rep w k).length then [L.winWire t w]
  else [L.winWire t w, L.cellWire t k (i + L.B - (rep w k).length) a]

/-- The assignments of the cells of the moment `t + 1`: after a step from the window `w` the
stack `k` is the list `rep w k` followed by the former stack without its top `B` letters. -/
def cellAssign (rep : ℕ → ℕ → List ℕ) (t : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L.κ).flatMap fun k => (List.range L.H).flatMap fun i =>
    (List.range L.A).map fun a =>
      (L.cellWire (t + 1) k i a,
        (List.range L.nW).flatMap fun w =>
          if L.cellCond rep k i a w then [L.cellCtl rep t k i a w] else [])

/-- The assignments of the step from the moment `t` to the moment `t + 1`: the flags and the
chain of the moment `t`, then the state and the cells of the moment `t + 1`. -/
def stepAssign (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ) (t : ℕ) : List (ℕ × List (List ℕ)) :=
  L.flagAssign t ++ L.chainAssign t ++ L.stateAssign ns t ++ L.cellAssign rep t

/-- The assignments of the tableau of `T` steps. -/
def assigns (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ) (T : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range T).flatMap (L.stepAssign ns rep)

end Layout

end Tableau

end Complexity
