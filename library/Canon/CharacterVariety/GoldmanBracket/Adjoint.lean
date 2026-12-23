/-
The adjoint representation of the special linear group.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic

/-!
# The adjoint representation of the special linear group

The group of matrices of determinant one acts by conjugation on its Lie algebra, the matrices of
trace zero.

## Main definitions

* `adjoint`: the representation of `SL_n(R)` on `sl_n(R)`.
-/

open Matrix LieAlgebra.SpecialLinear

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- The **adjoint representation** of `SL_n(R)` on its Lie algebra `sl_n(R)`, the matrices of trace
zero: `g` acts by `X ↦ g X g⁻¹`.

See more: standard textbooks -/
def adjoint {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    Representation R (SpecialLinearGroup n R) (sl n R) where
  toFun g :=
    { toFun := fun X => ⟨g.1 * X.1 * g⁻¹.1, by
        have hX : Matrix.trace X.1 = 0 := X.2
        show Matrix.trace (g.1 * X.1 * g⁻¹.1) = 0
        rw [trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
          SpecialLinearGroup.coe_one, one_mul, hX]⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun r X => Subtype.ext (by simp) }
  map_one' := by ext X : 2; simp
  map_mul' g h := by ext X : 2; simp [mul_assoc]

end ComparisonTheorems.GoldmanBracket
