import Canon.Lemmas.Complexity.Tableau.Basic
import Canon.Lemmas.Complexity.Window.Basic

/-!
# The tableau of a window machine

The steps of a window machine (`Complexity.WindowMachine`) on stacks of bounded height are
written as a reversible program of controlled negations, by the assignments of
`Complexity.Tableau.Layout.assigns`.

The wires lie in layers, one for each moment of time. A layer holds the control state, one wire
for each state (`ctrlWire`), and `H` cells for each stack, the top of the stack in the cell `0`,
with one wire for each letter in each cell (`cellWire`); a cell below the bottom of its stack
holds `true` on none of its wires. Behind the layer of the moment `t` lie the scratch wires of
the step from `t` to `t + 1`; `stride` is the distance between two layers.

The transition of the machine enters through two tables indexed by the numbers `w` of the
windows: a window is a control state together with the contents, empty or a letter, of the top
`window` cells of every stack, and its number has the control state as its remainder modulo the
number of states and the contents as the following digits in the base `numSymbols + 1`.

* `Complexity.WindowMachine.winStack`: the top letters of a stack that the number of a window
  stands for.
* `Complexity.WindowMachine.tabNs`, `Complexity.WindowMachine.tabRep`: the control state after a
  step from a window, and the letters that replace the top `window` letters of a stack.
* `Complexity.WindowMachine.tableauOps`: the program of `T` steps.

This file holds the definitions; the run of the program is computed in
`Canon.Lemmas.Complexity.Window.TableauRun`.
-/

namespace Complexity

namespace WindowMachine

variable (W : WindowMachine)

/-- The layout of the tableau of a window machine whose stacks have `H` cells and whose first
wire is `base`. -/
def layout (base H : ℕ) : Tableau.Layout where
  nS := W.numStates
  κ := W.numStacks
  A := W.numSymbols
  B := W.window
  H := H
  base := base

/-- The number of wires of a layer: the control state and the cells of the stacks. -/
def layerSize (H : ℕ) : ℕ :=
  W.numStates + W.numStacks * H * W.numSymbols

/-- The distance between two layers: the wires of a layer and the scratch wires of a step. -/
def stride (H : ℕ) : ℕ :=
  (W.layout 0 H).rowSize

/-- The wire that tells whether the control state at the moment `t` is `q`. -/
def ctrlWire (base H t q : ℕ) : ℕ :=
  base + t * W.stride H + q

/-- The wire that tells whether the cell `i` of the stack `k` holds the letter `γ` at the moment
`t`. -/
def cellWire (base H t k i γ : ℕ) : ℕ :=
  base + t * W.stride H + W.numStates + (k * H + i) * W.numSymbols + γ

/-- The number of wires of the tableau of `T` steps. -/
def tableauSize (H T : ℕ) : ℕ :=
  T * W.stride H + W.layerSize H

/-- The top letters of the stack `k` in the window of number `w`: the digits of the cells of the
stack, in the base `numSymbols + 1`, that are not `0`, each less one. -/
def winStack (w k : ℕ) : List ℕ :=
  (List.range W.window).filterMap fun i =>
    if w / (W.numStates * (W.numSymbols + 1) ^ (k * W.window + i)) % (W.numSymbols + 1) = 0
    then none
    else some (w / (W.numStates * (W.numSymbols + 1) ^ (k * W.window + i)) %
      (W.numSymbols + 1) - 1)

/-- The value of the transition on the window of number `w`. -/
def winAct (w : ℕ) : ℕ × List (ℕ × List ℕ) :=
  W.trans (w % W.numStates) ((List.range W.numStacks).map (W.winStack w))

/-- The control state after a step from the window of number `w`. -/
def tabNs (w : ℕ) : ℕ :=
  (W.winAct w).1

/-- The letters that replace the top `window` letters of the stack `k` in a step from the window
of number `w`: the letters that the step puts on top, then the letters of the window that the
step does not remove. -/
def tabRep (w k : ℕ) : List ℕ :=
  ((W.winAct w).2.getD k (0, [])).2 ++ (W.winStack w k).drop ((W.winAct w).2.getD k (0, [])).1

/-- The program of `T` steps of a window machine on stacks of `H` cells, on the wires from
`base` on: the controlled negations of the assignments of the tableau. -/
def tableauOps (base H T : ℕ) : List (List ℕ) :=
  ((W.layout base H).assigns W.tabNs W.tabRep T).flatMap Quantum.Wire.assignOps

end WindowMachine

end Complexity
