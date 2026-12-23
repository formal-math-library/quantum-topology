import Canon.AlgebraicTopology.DivisionAlgebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.CrossProduct
import Canon.Aliases.AlgebraF

open Polynomial Quaternion

instance : SMulCommClass ℝ ℍ[ℝ] ℍ[ℝ] where
  smul_comm r a b := (Algebra.mul_smul_comm r a b).symm

instance : IsScalarTower ℝ ℍ[ℝ] ℍ[ℝ] where
  smul_assoc r a b := Algebra.smul_mul_assoc r a b

/-- The cross product is an algebra structure on `ℝ³` (a bilinear multiplication) without a
two-sided identity: no `e` has `e × x = x = x × e` for all `x`.

Catalogue: ht-def-algebra-over-a-field. -/
theorem crossProduct_algebraStructure_no_identity :
    ¬ ∃ e : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ,
      (crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) e x = x ∧
        (crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) x e = x := by
  rintro ⟨e, he⟩
  have h0 : e = 0 := by
    have := (he e).1
    rw [cross_self] at this
    exact this.symm
  subst h0
  have := congrFun (he (Pi.single 0 1)).1 0
  simp at this

/-- The cross product is an algebra structure on `ℝ³` that is not associative:
`(e₀ × e₀) × e₁ = 0` but `e₀ × (e₀ × e₁) = -e₁`.

Catalogue: ht-def-algebra-over-a-field. -/
theorem crossProduct_algebraStructure_not_assoc :
    ¬ ∀ x y z : Fin 3 → ℝ,
      (crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
          ((crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) x y) z =
        (crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) x
          ((crossProduct : LinearMap.BilinMap ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) y z) := by
  intro h
  have := congrFun (h (Pi.single 0 1) (Pi.single 0 1) (Pi.single 1 1)) 1
  simp [cross_apply] at this

/-- `ℂ`, with its usual multiplication, is a division algebra over `ℝ`: a division algebra
structure on `ℝ²`. For `a ≠ 0` the equations `a x = b` and `x a = b` are solved by `a⁻¹ b` and
`b a⁻¹`.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem isDivisionAlgebra_complex : LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ ℂ) :=
  ⟨inferInstance, fun a ha b => ⟨a⁻¹ * b, mul_inv_cancel_left₀ ha b⟩,
    fun a ha b => ⟨b * a⁻¹, inv_mul_cancel_right₀ ha b⟩⟩

/-- The quaternions `ℍ`, with their usual multiplication, are a division algebra over `ℝ`: a
division algebra structure on `ℝ⁴`.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem isDivisionAlgebra_quaternion : LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ ℍ[ℝ]) :=
  ⟨inferInstance, fun a ha b => ⟨a⁻¹ * b, mul_inv_cancel_left₀ ha b⟩,
    fun a ha b => ⟨b * a⁻¹, inv_mul_cancel_right₀ ha b⟩⟩

/-- `ℂ` and the quaternions `ℍ`, with their usual multiplications, are division algebras over `ℝ`.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem isDivisionAlgebra_complex_quaternion :
    LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ ℂ) ∧
      LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ ℍ[ℝ]) :=
  ⟨isDivisionAlgebra_complex, isDivisionAlgebra_quaternion⟩

/-- Coordinatewise multiplication `(a₁, a₂)(b₁, b₂) = (a₁ b₁, a₂ b₂)` on `ℝ²` is not a division
algebra structure: `(1, 0) x = (1, 1)` has no solution (`(1, 0)(0, 1) = 0` is a zero divisor),
although `(1, 1)` is a two-sided identity.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem not_isDivisionAlgebra_pi_fin_two :
    ¬ LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ (Fin 2 → ℝ)) := by
  intro h
  have ha : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 => by simpa using congrFun h0 0
  obtain ⟨x, hx⟩ := h.surjective_left ![1, 0] ha ![1, 1]
  have := congrFun hx 1
  simp at this

/-- `ℝ⁰` carries no division algebra structure: every bilinear multiplication on the zero space
fails to be a division algebra.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem not_isDivisionAlgebra_fin_zero (m : LinearMap.BilinMap ℝ (Fin 0 → ℝ) (Fin 0 → ℝ)) :
    ¬ LinearMap.IsDivisionAlgebra m :=
  fun h => not_nontrivial (Fin 0 → ℝ) h.nontrivial

/-- The polynomial algebra `ℝ[X]` has no zero divisors but is not a division algebra: `X x = 1` has
no solution. Solvability is not the absence of zero divisors outside finite dimension.

Catalogue: ht-def-division-algebra-structure-on. -/
theorem not_isDivisionAlgebra_polynomial :
    (∀ a b : ℝ[X], a * b = 0 → a = 0 ∨ b = 0) ∧
      ¬ LinearMap.IsDivisionAlgebra (LinearMap.mul ℝ ℝ[X]) := by
  refine ⟨fun a b => mul_eq_zero.mp, fun h => ?_⟩
  obtain ⟨p, hp⟩ := h.surjective_left X X_ne_zero 1
  have hXp : X * p = 1 := hp
  exact not_isUnit_X ⟨⟨X, p, hXp, (mul_comm p X).trans hXp⟩, rfl⟩

namespace AliasAgreement.AlgebraF
open TensorProduct Matrix

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-algebra-over-a-field. -/
theorem bilinMap_agreement (n : ℕ) (mul : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    (∃ μ : LinearMap.BilinMap ℝ (Fin n → ℝ) (Fin n → ℝ), ∀ a b, μ a b = mul a b) ↔
      (∀ a b c, mul a (b + c) = mul a b + mul a c) ∧
      (∀ a b c, mul (a + b) c = mul a c + mul b c) ∧
      (∀ (α : ℝ) a b, α • mul a b = mul (α • a) b ∧ α • mul a b = mul a (α • b)) := by
  first
  | exact Aliases.AlgebraF.bilinMap_agreement
      (n := n)
      (mul := mul)
  | exact Aliases.AlgebraF.bilinMap_agreement
      (n := n)
      (mul := mul) ..
  | (apply Aliases.AlgebraF.bilinMap_agreement <;> assumption)

end AliasAgreement.AlgebraF
