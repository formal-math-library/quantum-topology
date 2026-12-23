/-
The real character and the real trace form of matrices over a real division algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Real.Basic

/-!
# The real character of the standard representation

A matrix over a real algebra `K`, such as `ℝ`, `ℂ` or the quaternions, acts on the real vector
space `Kⁿ`.  The trace of this action is the real character; on products it gives the real trace
form.

## Main definitions

* `Goldman.realCharacter A`: the trace over `ℝ` of `v ↦ A v` on `Kⁿ`.
* `Goldman.realTraceForm K n`: the form `(X, Y) ↦ realCharacter (X * Y)`.
-/

noncomputable section

namespace Goldman

variable {K : Type*} [Ring K] [Algebra ℝ K] {n : Type*} [Fintype n]

/-- The map `v ↦ A v` of `Kⁿ`, as a real linear map. -/
def realLinearAction (A : Matrix n n K) : (n → K) →ₗ[ℝ] (n → K) where
  toFun v := A.mulVec v
  map_add' v w := A.mulVec_add v w
  map_smul' c v := A.mulVec_smul c v

/-- The real character of the standard representation: the trace over `ℝ` of the action of a
matrix on `Kⁿ`, that is `tr`, `2 Re tr` and `4 Re tr` for `K = ℝ`, `ℂ` and the quaternions.

See more: goldman-invariant-functions p.20
Convention: `K` acts on column vectors from the left, and the trace is `LinearMap.trace`, which is `0` when `Kⁿ` has no finite basis; it is meant for `K` of finite dimension over `ℝ`. -/
def realCharacter (A : Matrix n n K) : ℝ :=
  LinearMap.trace ℝ (n → K) (realLinearAction A)

/-- The real character is additive. -/
theorem realCharacter_add (A B : Matrix n n K) :
    realCharacter (A + B) = realCharacter A + realCharacter B := by
  rw [realCharacter, show realLinearAction (A + B) = realLinearAction A + realLinearAction B from
    LinearMap.ext fun v => A.add_mulVec B v, map_add]
  rfl

/-- The real character commutes with real scalars. -/
theorem realCharacter_smul (c : ℝ) (A : Matrix n n K) :
    realCharacter (c • A) = c * realCharacter A := by
  rw [realCharacter, show realLinearAction (c • A) = c • realLinearAction A from
    LinearMap.ext fun v => Matrix.smul_mulVec c A v, map_smul]
  rfl

variable (K n) in
/-- The real trace form `(X, Y) ↦ tr_ℝ (X Y)` of the standard representation.

See more: goldman-invariant-functions p.20 -/
def realTraceForm : LinearMap.BilinForm ℝ (Matrix n n K) :=
  LinearMap.mk₂ ℝ (fun X Y => realCharacter (X * Y))
    (fun X X' Y => by rw [Matrix.add_mul, realCharacter_add])
    (fun c X Y => by rw [Matrix.smul_mul, realCharacter_smul, smul_eq_mul])
    (fun X Y Y' => by rw [Matrix.mul_add, realCharacter_add])
    (fun c X Y => by rw [Matrix.mul_smul, realCharacter_smul, smul_eq_mul])

end Goldman
