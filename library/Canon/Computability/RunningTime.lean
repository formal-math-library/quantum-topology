import Canon.Computability.RAM
import Mathlib.Data.Nat.Find

/-!
# The running time of a program for a random access machine

A program for the machine of `Canon.Computability.RAM` is run on an input by executing its
first instruction and then one instruction after the other, as the branching instructions
direct, until a halt instruction is reached. Under the uniform-cost measure every executed
instruction costs one unit of time, and the running time is the total: the number of
instructions that are executed.

## Main definitions

* `RAM.runningTime P m`: the running time of the program `P` on the input held by the memory
  `m`, if the run reaches a halt instruction.
-/

namespace RAM

open Classical in
/-- The running time of the program `P` on the input held by the memory `m`, under the
uniform-cost measure. The machine starts at the first instruction of `P` on the memory `m` and
executes one instruction after the other until it stands at a halt instruction. If that
happens after `k` instructions, the running time is `k + 1`: one unit of time for each of
these `k` instructions, whatever its kind and whatever the numbers it operates on, and one
unit for the halt instruction.

See more: shoup-computational-intro p.72
See more: shoup-computational-intro p.71
See more: shoup-computational-intro p.72
Convention: the value is `none` when the run reaches no halt instruction, because it goes on for ever or because the machine is stuck (a division by zero, an indirect reference through a negative number, a position outside the program); the final `halt` is an executed instruction and is charged, so the program that is `halt` alone has running time 1. -/
noncomputable def runningTime (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) : Option ℕ :=
  if h : ∃ k pc m', (exec P m) k = some (pc, m') ∧ P[pc]? = some ⟨_, Instruction.halt⟩ then
    some (Nat.find h + 1)
  else none

end RAM
