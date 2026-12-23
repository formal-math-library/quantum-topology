/-
Tests for Lie algebras given by an antisymmetric bracket.
-/
import Canon.Algebra.Lie.SkewBracket
import Canon.Algebra.Lie.Structure
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Lie algebras over a field of characteristic zero

* Laws: the bracket vanishes on the diagonal, and the Jacobi identity reads as a derivation rule.
* Link: a bilinear map is the bracket of a `LieAlgebra.SkewBracket` exactly when it is the bracket
  of a `LieAlgebraStructure`; every Lie algebra of Mathlib over the field gives one.
* Examples: `ℚ³` with the cross product, the matrices of size two over `ℂ` with the commutator,
  and the zero bracket.
* Non-examples: the product of matrices, which is not antisymmetric; a bilinear map on `ℚ²` with
  the Jacobi identity that is not antisymmetric; and a bracket on `ℚ³` that is antisymmetric and
  fails the Jacobi identity.
-/

namespace LieAlgebra.SkewBracketSanity

section Laws

variable {F : Type*} [Field F] [CharZero F] {g : Type*} [AddCommGroup g] [Module F g]

/-- The bracket of an element with itself is zero. -/
theorem bracket_self (L : SkewBracket F g) (x : g) : L.bracket x x = 0 := by
  have h := L.antisymm x x
  have h2 : (2 : F) • L.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

/-- The Jacobi identity as a derivation rule: `[x, [y, z]] = [[x, y], z] + [y, [x, z]]`. -/
theorem bracket_leibniz (L : SkewBracket F g) (x y z : g) :
    L.bracket x (L.bracket y z) = L.bracket (L.bracket x y) z + L.bracket y (L.bracket x z) := by
  have h := L.jacobi x y z
  rw [L.antisymm z (L.bracket x y), L.antisymm z x, map_neg] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- A bilinear map is an antisymmetric bracket with the Jacobi identity exactly when it is a
bracket that vanishes on the diagonal with the Jacobi identity: the two notions of Lie algebra
structure agree over a field of characteristic zero. -/
theorem exists_skewBracket_iff (b : g →ₗ[F] g →ₗ[F] g) :
    (∃ L : SkewBracket F g, L.bracket = b) ↔ ∃ B : LieAlgebraStructure F g, B.bracket = b := by
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨⟨L.bracket, bracket_self L, fun x y z => ?_⟩, rfl⟩
    have h := L.jacobi z x y
    rw [L.antisymm z (L.bracket x y), L.antisymm x (L.bracket y z),
      L.antisymm y (L.bracket z x)] at h
    rw [← neg_eq_zero, ← h]
    abel
  · rintro ⟨B, rfl⟩
    have hanti : ∀ x y, B.bracket x y = -B.bracket y x := fun x y => by
      have h := B.bracket_self (x + y)
      simp only [map_add, LinearMap.add_apply, B.bracket_self, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨⟨B.bracket, hanti, fun x y z => ?_⟩, rfl⟩
    have h := B.jacobi y z x
    rw [hanti (B.bracket y z) x, hanti (B.bracket z x) y, hanti (B.bracket x y) z] at h
    rw [← neg_eq_zero, ← h]
    abel

/-- The bracket of a Lie algebra of Mathlib over `F` is an antisymmetric bracket with the Jacobi
identity. -/
theorem exists_bracket_eq_lie (g : Type*) [LieRing g] [LieAlgebra F g] :
    ∃ L : SkewBracket F g, ∀ x y, L.bracket x y = ⁅x, y⁆ :=
  ⟨⟨LinearMap.mk₂ F (fun x y : g => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul,
    fun x y => (lie_skew x y).symm, fun x y z => lie_jacobi x y z⟩, fun _ _ => rfl⟩

/-- The zero bracket makes every vector space a Lie algebra. -/
theorem exists_bracket_eq_zero : ∃ L : SkewBracket F g, ∀ x y, L.bracket x y = 0 :=
  ⟨⟨0, fun _ _ => by simp, fun _ _ _ => by simp⟩, fun _ _ => rfl⟩

end Laws

section Examples

open Matrix

attribute [local instance] LieRing.ofAssociativeRing

/-- The cross product makes `ℚ³` a Lie algebra. -/
theorem exists_bracket_eq_cross :
    ∃ L : SkewBracket ℚ (Fin 3 → ℚ), ∀ x y, L.bracket x y = x ⨯₃ y :=
  ⟨⟨crossProduct, fun x y => (cross_anticomm y x).symm, fun x y z => jacobi_cross x y z⟩,
    fun _ _ => rfl⟩

/-- The commutator makes the matrices of size two over `ℂ` a Lie algebra, of finite dimension
over `ℂ`. -/
theorem exists_bracket_eq_commutator :
    ∃ L : SkewBracket ℂ (Matrix (Fin 2) (Fin 2) ℂ), ∀ x y, L.bracket x y = x * y - y * x := by
  obtain ⟨L, hL⟩ := exists_bracket_eq_lie (F := ℂ) (Matrix (Fin 2) (Fin 2) ℂ)
  exact ⟨L, fun x y => by rw [hL, Ring.lie_def]⟩

/-- The product of matrices is not a Lie bracket: it is not antisymmetric. -/
theorem not_exists_bracket_eq_mul :
    ¬ ∃ L : SkewBracket ℂ (Matrix (Fin 2) (Fin 2) ℂ), ∀ x y, L.bracket x y = x * y := by
  rintro ⟨L, hL⟩
  have h := L.antisymm 1 1
  rw [hL, mul_one] at h
  have h2 := congrFun (congrFun h 0) 0
  simp only [one_apply_eq] at h2
  norm_num at h2

/-- A bilinear map with the Jacobi identity that is not a Lie bracket: on `ℚ²` the map
`(x, y) ↦ x₀ y₀ e₁` is symmetric and all its double brackets vanish, but it is not
antisymmetric. -/
theorem not_exists_bracket_eq_symmetric :
    ¬ ∃ L : SkewBracket ℚ (Fin 2 → ℚ),
      ∀ x y, L.bracket x y = (x 0 * y 0) • (Pi.single 1 1 : Fin 2 → ℚ) := by
  rintro ⟨L, hL⟩
  have h := congrFun (L.antisymm (Pi.single 0 1) (Pi.single 0 1)) 1
  simp only [hL] at h
  simp at h
  norm_num at h

/-- An antisymmetric bilinear map that is not a Lie bracket: the cross product on `ℚ³` followed
by a cyclic shift of the coordinates fails the Jacobi identity. -/
theorem not_exists_bracket_eq_shift_cross :
    ¬ ∃ L : SkewBracket ℚ (Fin 3 → ℚ), ∀ x y i, L.bracket x y i = (x ⨯₃ y) (i + 1) := by
  rintro ⟨L, hL⟩
  have hb : ∀ x y, L.bracket x y = fun i => (x ⨯₃ y) (i + 1) := fun x y => funext (hL x y)
  have h := congrFun (L.jacobi (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 0
  simp only [hb, cross_apply] at h
  simp at h

end Examples

end LieAlgebra.SkewBracketSanity
