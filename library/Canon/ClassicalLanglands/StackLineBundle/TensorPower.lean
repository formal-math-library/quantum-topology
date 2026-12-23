/-
Tensor powers of modules on a stack over a scheme.
-/
import Canon.ClassicalLanglands.StackLineBundle.Tensor

/-!
# Tensor powers of modules on a stack

## Main definitions

* `AlgebraicGeometry.StackModule.tensorPow L k`: the tensor power `L^{⊗ k}`.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The tensor powers `L^{⊗ k}` of a module on a stack, with the structure sheaf for `k = 0`.

See more: standard textbooks -/
def tensorPow (L : StackModule π) : ℕ → StackModule π
  | 0 => const π (Scheme.Modules.structureModule B)
  | k + 1 => (tensorPow L k).tensor L

@[simp]
theorem tensorPow_zero (L : StackModule π) :
    L.tensorPow 0 = const π (Scheme.Modules.structureModule B) :=
  rfl

@[simp]
theorem tensorPow_succ (L : StackModule π) (k : ℕ) :
    L.tensorPow (k + 1) = (L.tensorPow k).tensor L :=
  rfl

end AlgebraicGeometry.StackModule

end
