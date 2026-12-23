import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Möbius transformations of the Riemann sphere

`Matrix.SpecialLinearGroup.mobiusMap g` is the Möbius (fractional linear) transformation
`z ↦ (a z + b) / (c z + d)` of the Riemann sphere `Ĉ = ℂ ∪ {∞}` attached to a matrix
`g = [[a, b], [c, d]]` of `SL(2, ℂ)`.
-/

open scoped MatrixGroups OnePoint

namespace Matrix.SpecialLinearGroup

/-- The *Möbius transformation* of the Riemann sphere `Ĉ = ℂ ∪ {∞}` (`OnePoint ℂ`) given by a
matrix `g = [[a, b], [c, d]]` of `SL(2, ℂ)`: the map `z ↦ (a z + b) / (c z + d)`. In full: a
finite `z` with `c z + d ≠ 0` goes to `(a z + b) / (c z + d)`, the pole `z = -d / c` (when
`c ≠ 0`) goes to `∞`, and `∞` goes to `a / c` when `c ≠ 0` and to `∞` when `c = 0`.
See more: zagier-elliptic-modular-forms-123 p.3 -/
noncomputable def mobiusMap (g : SL(2, ℂ)) (z : OnePoint ℂ) : OnePoint ℂ :=
  z.elim (if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ)) fun z =>
    if g 1 0 * z + g 1 1 = 0 then ∞
    else (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ)

end Matrix.SpecialLinearGroup
