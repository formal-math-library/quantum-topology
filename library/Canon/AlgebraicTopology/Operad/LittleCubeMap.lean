import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Order.Interval.Set.Basic

/-!
# Little cubes as maps

A little `n`-cube, as a map from the open unit cube `(0, 1)ⁿ` to the closed unit cube `[0, 1]ⁿ`
that is a product of increasing affine maps of the coordinates.
-/

namespace Operad

/-- A map `f` from the open unit cube `(0, 1)ⁿ` to the closed unit cube `[0, 1]ⁿ` is a *little
`n`-cube* when it is a linear embedding with axes parallel to the coordinate axes: there are real
numbers `0 ≤ xᵢ < yᵢ ≤ 1` such that the `i`-th coordinate of `f t` is `(yᵢ - xᵢ) tᵢ + xᵢ` for
every point `t` of the open cube and every `i`.  The cubes are the products, over `Fin n`, of the
open and of the closed unit interval.  For `n = 0`, which the source leaves out, both cubes are
points and their one map is a little cube.

See more: may-geometry-iterated-loop-spaces p.21 -/
def IsLittleCube {n : ℕ}
    (f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)) : Prop :=
  ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < y i ∧ y i ≤ 1) ∧
    ∀ t i, (f t).1 i = (y i - x i) * t.1 i + x i

end Operad
