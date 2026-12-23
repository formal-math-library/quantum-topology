import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The modular group

The group of `2 × 2` integer matrices of determinant one, as a name for Mathlib's special linear
group `Matrix.SpecialLinearGroup (Fin 2) ℤ`.
-/

/-- The modular group `SL₂(ℤ)`: the `2 × 2` matrices with integer entries and determinant `1`.
It is Mathlib's special linear group of degree two over `ℤ`, whose group law is matrix
multiplication.
See more: egno-tensor-categories p.247
See more: zagier-elliptic-modular-forms-123 p.3 -/
abbrev ModularGroupSL2Z : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ
