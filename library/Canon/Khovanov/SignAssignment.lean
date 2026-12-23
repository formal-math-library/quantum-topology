/-
Signs on the edges of the cube of smoothings of a link diagram.
-/
import Canon.Khovanov.Basic

/-!
# Sign assignments on the cube of smoothings

The maps along the edges of the cube of smoothings of a diagram commute around every square.  A
complex is obtained from the cube by multiplying the edge maps with signs that turn every square
into an anticommuting one.  This file names such families of signs.

## Main definitions

* `KhovanovB.IsSignAssignment D σ`: `σ` gives a sign to every edge of the cube of smoothings of
  `D` so that every square anticommutes.
-/

namespace KhovanovB

open Diagram

/-- A sign assignment of the cube of smoothings of the diagram `D`: a number `σ s c`, equal to `1`
or `-1`, for every state `s` and crossing `c`, thought of as the sign of the edge that leaves `s`
and changes `c` from the 0-smoothing to the 1-smoothing, such that on every square of the cube the
product of the two signs along one side is minus the product along the other side.  Commuting
squares of edge maps then become anticommuting squares.  The standard one is
`KhovanovB.edgeSign`, which depends on the order of the crossings.

See more: lipshitz-sarkar-khovanov-homotopy-type p.31
See more: bar-natan-khovanov-2002 p.7
Convention: the sign `(-1)^ξ` is the assignment `edgeSign`; the predicate is a 1-cochain with coboundary `1`, written as `±1`; a sign is recorded also at a pair `(s, c)` with the 1-smoothing at `c` in `s`, where there is no edge; these values enter no map. -/
def IsSignAssignment (D : PD) (σ : D.State → D.Crossing → ℤ) : Prop :=
  (∀ s c, σ s c = 1 ∨ σ s c = -1) ∧
    ∀ s c c', c ≠ c' → s c = false → s c' = false →
      σ s c * σ (Function.update s c true) c' = -(σ s c' * σ (Function.update s c' true) c)

end KhovanovB
