/-
Tests for the extended torus algebra.
-/
import Canon.BorderedFloer.ExtendedTorusAlgebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the extended torus algebra

The four arrows are matrices; products of them give every path, and these with the two
idempotents form a basis of 24 elements.
-/

namespace BorderedFloer.ExtendedTorusAlgebraTest

open BorderedFloer

local instance decidableEqDualNumber : DecidableEq (DualNumber (ZMod 2)) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun h => TrivSqZeroExt.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Square matrices of size four over the dual numbers. -/
abbrev DualMatrix : Type :=
  Matrix (Fin 4) (Fin 4) (DualNumber (ZMod 2))

/-- The matrix unit at `(i, j)`, times `U` if the path passes the base point. -/
def path (passes : Bool) (i j : Fin 4) : DualMatrix :=
  fun a b => if a = i ∧ b = j then
    (if passes then TrivSqZeroExt.inr 1 else TrivSqZeroExt.inl 1) else 0

/-- The four arrows `ρ₀, ρ₁, ρ₂, ρ₃`. -/
def arrow (i : Fin 4) : DualMatrix :=
  ![path true 3 0, path false 0 1, path false 1 2, path false 2 3] i

/-- The two idempotents. -/
def vertex (i : Fin 2) : DualMatrix :=
  ![path false 0 0 + path false 2 2, path false 1 1 + path false 3 3] i

/-- Membership, entry by entry. -/
theorem mem_of_fst {M : DualMatrix} (h : (∀ i j, j < i → (M i j).fst = 0) ∧
    (M 0 0).fst = (M 2 2).fst ∧ (M 1 1).fst = (M 3 3).fst) : M ∈ extendedTorusSubalgebra :=
  h

/-- All four arrows lie in the algebra, `ρ₀` among them. -/
theorem arrow_mem : ∀ i, arrow i ∈ extendedTorusSubalgebra := fun i =>
  mem_of_fst (by revert i; decide +kernel)

/-- So does every path that passes the base point once. -/
theorem path_passing_mem : ∀ i j, path true i j ∈ extendedTorusSubalgebra := fun i j =>
  mem_of_fst (by revert i j; decide +kernel)

/-- Both idempotents lie in the algebra. -/
theorem vertex_mem : ∀ i, vertex i ∈ extendedTorusSubalgebra := fun i =>
  mem_of_fst (by revert i; decide +kernel)

/-- The idempotents do not split: the quiver has two vertices. -/
theorem half_vertex_not_mem :
    path false 0 0 ∉ extendedTorusSubalgebra ∧ path false 3 3 ∉ extendedTorusSubalgebra := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (path false 0 0 0 0).fst = (path false 0 0 2 2).fst := h.2.1
    revert h'
    decide +kernel
  · have h' : (path false 3 3 1 1).fst = (path false 3 3 3 3).fst := h.2.2
    revert h'
    decide +kernel

/-- There is no path backwards that avoids the base point. -/
theorem backwards_not_mem : path false 3 0 ∉ extendedTorusSubalgebra := fun h => by
  have h' : (path false 3 0 3 0).fst = 0 := h.1 3 0 (by decide)
  revert h'
  decide +kernel

/-- Consecutive arrows compose and an arrow after its successor gives zero. -/
theorem arrow_mul : ∀ i, arrow i * arrow (i - 1) = 0 ∧ arrow i * arrow (i + 1) ≠ 0 := by
  decide +kernel

/-- A path through the base point twice vanishes; the longest paths have seven arrows. -/
theorem arrow_mul_twice :
    arrow 0 * arrow 1 * arrow 2 * arrow 3 * arrow 0 = 0 ∧
      arrow 1 * arrow 2 * arrow 3 * arrow 0 * arrow 1 * arrow 2 * arrow 3 ≠ 0 := by
  decide +kernel

/-- The sum of the four cycles is the scalar `U`. -/
theorem cycles_eq_scalar :
    arrow 1 * arrow 2 * arrow 3 * arrow 0 + arrow 2 * arrow 3 * arrow 0 * arrow 1 +
      arrow 3 * arrow 0 * arrow 1 * arrow 2 + arrow 0 * arrow 1 * arrow 2 * arrow 3 =
        Matrix.diagonal fun _ => TrivSqZeroExt.inr 1 := by
  decide +kernel

/-- Every path that passes the base point is a product with the factor `ρ₀`, so with the eight
paths that avoid it the arrows and idempotents span. -/
theorem path_passing_eq : ∀ i j : Fin 4,
    path true i j =
      ![arrow 1 * arrow 2 * arrow 3, arrow 2 * arrow 3, arrow 3, vertex 1] i * arrow 0 *
        ![vertex 0, arrow 1, arrow 1 * arrow 2, arrow 1 * arrow 2 * arrow 3] j := by
  decide +kernel

/-- The number of elements: `2 ^ 24`, for two idempotents and twenty-two paths. -/
theorem natCard_eq : Nat.card extendedTorusSubalgebra = 2 ^ 24 := by
  have e : extendedTorusSubalgebra ≃
      torusSubalgebra × Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    { toFun := fun a => (⟨a.1.map TrivSqZeroExt.fst, a.2⟩, a.1.map TrivSqZeroExt.snd)
      invFun := fun x => ⟨Matrix.of fun i j => TrivSqZeroExt.inl (x.1.1 i j) +
        TrivSqZeroExt.inr (x.2 i j), by
          show Matrix.map _ TrivSqZeroExt.fst ∈ torusSubalgebra
          convert x.1.2 using 1
          ext i j
          simp⟩
      left_inv := fun a => Subtype.ext (Matrix.ext fun i j => by
        apply TrivSqZeroExt.ext <;> simp)
      right_inv := fun x => Prod.ext (Subtype.ext (Matrix.ext fun i j => by simp))
        (Matrix.ext fun i j => by simp) }
  have e' : torusSubalgebra ≃ (Fin 8 → ZMod 2) :=
    { toFun := fun a => ![TorusAlgebra.e₀ a, TorusAlgebra.e₁ a, TorusAlgebra.r₁ a,
        TorusAlgebra.r₂ a, TorusAlgebra.r₃ a, TorusAlgebra.r₁₂ a, TorusAlgebra.r₂₃ a,
        TorusAlgebra.r₁₂₃ a]
      invFun := fun v =>
        TorusAlgebra.ofCoeffs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      left_inv := TorusAlgebra.ofCoeffs_coeff
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr e', Matrix, Nat.card_fun, Nat.card_fun,
    Nat.card_fun]
  simp

end BorderedFloer.ExtendedTorusAlgebraTest
