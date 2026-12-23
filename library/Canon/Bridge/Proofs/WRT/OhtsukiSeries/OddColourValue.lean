/-
The surgery ratio of a diagram in the colours of odd dimension.
-/
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# The surgery ratio in the colours of odd dimension

`Canon.LinkDiagram.oddColourValue D r z` is the bracket at `A = z` of a diagram with every
component coloured by the Kirby colour of the dimensions `1, 3, …` below the odd number `r`,
divided by the values of the unknots framed `±1` to the powers of the two inertia indices.  At a
primitive `4r`-th root of unity it is the surgery formula of the `SO(3)` invariant at `q = z⁴`,
without the factors that make `Canon.LinkDiagram.so3RTValue` symmetric in the inertia indices.
-/

noncomputable section

namespace Canon.LinkDiagram

/-- The surgery ratio of `D` at `A = z` in the colours of odd dimension below `r`. -/
def oddColourValue (D : LinkDiagram) (r : ℕ) (z : ℂˣ) : ℂ :=
  bracketEval z (D.evenKirbyBracket r) /
    (bracketEval z (curl.evenKirbyBracket r) ^ D.positiveIndex *
      bracketEval z (curl.mirror.evenKirbyBracket r) ^ D.negativeIndex)

end Canon.LinkDiagram

end
