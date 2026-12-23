/-
Matrices of partial maps with matrix coefficients.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices of partial maps

A partial map between two finite sets that carries a square matrix at each of its values is a
matrix between copies of the sets, and composites of partial maps give products.

## Main definitions

* `BorderedFloer.CurvePairing.Edge`: a value with its coefficient.
* `BorderedFloer.CurvePairing.edgeMatrix`: the matrix of a partial map.

## Main statements

* `BorderedFloer.CurvePairing.edgeMatrix_mul`: composition.
* `BorderedFloer.CurvePairing.edgeMatrix_anticomm`: partial inverses give a contraction.
-/

namespace BorderedFloer.CurvePairing

variable {n : ℕ} {X Y Z : Type*}

/-- A value with a coefficient, or none. -/
abbrev Edge (Y : Type*) (n : ℕ) : Type _ :=
  Option (Y × Matrix (Fin n) (Fin n) (ZMod 2))

namespace Edge

/-- The row of an edge. -/
def row [DecidableEq Y] (a : Edge Y n) (c : Fin n) (y : Y × Fin n) : ZMod 2 :=
  match a with
  | none => 0
  | some (y', M) => if y.1 = y' then M c y.2 else 0

@[simp] theorem row_none [DecidableEq Y] (c : Fin n) (y : Y × Fin n) :
    row (none : Edge Y n) c y = 0 := rfl

@[simp] theorem row_some [DecidableEq Y] (y' : Y) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (c : Fin n)
    (y : Y × Fin n) : row (some (y', M)) c y = if y.1 = y' then M c y.2 else 0 := rfl

/-- An edge with its coefficient multiplied from the left. -/
def scale (M : Matrix (Fin n) (Fin n) (ZMod 2)) (a : Edge Y n) : Edge Y n :=
  a.map fun yN => (yN.1, M * yN.2)

@[simp] theorem scale_none (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    scale M (none : Edge Y n) = none := rfl

@[simp] theorem scale_some (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (yN : Y × Matrix (Fin n) (Fin n) (ZMod 2)) : scale M (some yN) = some (yN.1, M * yN.2) := rfl

/-- The composite of an edge and a partial map. -/
def comp (a : Edge Y n) (g : Y → Edge Z n) : Edge Z n :=
  match a with
  | none => none
  | some (y, M) => scale M (g y)

@[simp] theorem comp_none (g : Y → Edge Z n) : comp (none : Edge Y n) g = none := rfl

@[simp] theorem comp_some (y : Y) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (g : Y → Edge Z n) :
    comp (some (y, M)) g = scale M (g y) := rfl

/-- Composition is associative. -/
theorem comp_assoc {W : Type*} (a : Edge Y n) (g : Y → Edge Z n) (h : Z → Edge W n) :
    (a.comp g).comp h = a.comp fun y => (g y).comp h := by
  rcases a with - | ⟨y, M⟩
  · rfl
  · rcases hg : g y with - | ⟨z, N⟩
    · simp [hg]
    · rcases hh : h z with - | ⟨v, K⟩ <;> simp [hg, hh, scale, Matrix.mul_assoc]

/-- The unit changes nothing. -/
@[simp] theorem scale_one (a : Edge Y n) : scale 1 a = a := by
  rcases a with - | ⟨y, M⟩ <;> simp [scale]

/-- The row of a multiple. -/
theorem row_scale [DecidableEq Y] (M : Matrix (Fin n) (Fin n) (ZMod 2)) (a : Edge Y n) (c : Fin n)
    (y : Y × Fin n) : (scale M a).row c y = ∑ c', M c c' * a.row c' y := by
  rcases a with - | ⟨y', N⟩
  · simp [scale]
  · by_cases h : y.1 = y' <;> simp [scale, h, Matrix.mul_apply]

end Edge

/-- The matrix of a partial map with coefficients. -/
def edgeMatrix [DecidableEq Y] (f : X → Edge Y n) :
    Matrix (X × Fin n) (Y × Fin n) (ZMod 2) :=
  Matrix.of fun a b => (f a.1).row a.2 b

/-- An entry of the matrix of a partial map. -/
theorem edgeMatrix_apply [DecidableEq Y] (f : X → Edge Y n) (a : X × Fin n) (b : Y × Fin n) :
    edgeMatrix f a b = (f a.1).row a.2 b := rfl

/-- Only values carry nonzero entries. -/
theorem exists_eq_some_of_edgeMatrix_ne_zero [DecidableEq Y] {f : X → Edge Y n} {a : X × Fin n}
    {b : Y × Fin n} (h : edgeMatrix f a b ≠ 0) : ∃ M, f a.1 = some (b.1, M) := by
  rw [edgeMatrix_apply] at h
  rcases hf : f a.1 with - | ⟨y, M⟩
  · simp [hf] at h
  · rw [hf, Edge.row_some] at h
    split_ifs at h with hy
    · exact ⟨M, by rw [hy]⟩
    · exact absurd rfl h

/-- Composites give products. -/
theorem edgeMatrix_mul [Fintype Y] [DecidableEq Y] [DecidableEq Z] (f : X → Edge Y n)
    (g : Y → Edge Z n) : edgeMatrix f * edgeMatrix g = edgeMatrix fun x => (f x).comp g := by
  ext a b
  simp only [Matrix.mul_apply, edgeMatrix_apply, Fintype.sum_prod_type]
  rcases f a.1 with - | ⟨y, M⟩
  · simp
  · rw [Finset.sum_eq_single y (fun y' _ h => by simp [h]) (by simp), Edge.comp_some]
    rcases g y with - | ⟨z, M'⟩
    · simp
    · by_cases h : b.1 = z <;> simp [h, Edge.scale, Matrix.mul_apply]

/-- The product vanishes when no value of the first map has a value under the second. -/
theorem edgeMatrix_mul_eq_zero [Fintype Y] [DecidableEq Y] [DecidableEq Z] {f : X → Edge Y n}
    {g : Y → Edge Z n} (h : ∀ x y M, f x = some (y, M) → g y = none) :
    edgeMatrix f * edgeMatrix g = 0 := by
  rw [edgeMatrix_mul]
  ext a b
  rw [edgeMatrix_apply]
  rcases hf : f a.1 with - | ⟨y, M⟩
  · simp
  · simp [h _ _ _ hf]

/-- Two partial maps that are inverse to each other and one of which is defined at each point
anticommute to the identity. -/
theorem edgeMatrix_anticomm [Fintype X] [DecidableEq X] {f g : X → Edge X n}
    (h : ∀ x, ((f x).comp g = some (x, 1) ∧ g x = none) ∨
      ((g x).comp f = some (x, 1) ∧ f x = none)) :
    edgeMatrix f * edgeMatrix g + edgeMatrix g * edgeMatrix f = 1 := by
  rw [edgeMatrix_mul, edgeMatrix_mul]
  ext a b
  simp only [Matrix.add_apply, edgeMatrix_apply]
  rcases h a.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    · simp only [h₁, h₂, Edge.comp_none, Edge.row_none, Edge.row_some, add_zero, zero_add]
      obtain ⟨x, c⟩ := a
      obtain ⟨y, c'⟩ := b
      by_cases hxy : y = x <;> simp [hxy, Matrix.one_apply, Ne.symm]

end BorderedFloer.CurvePairing
