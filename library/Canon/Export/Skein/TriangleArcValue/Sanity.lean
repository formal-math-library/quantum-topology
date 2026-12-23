import Canon.Export.Skein.TriangleArcValue
import Canon.Lemmas.QuantumTrace.TriangleValues
import Canon.Lemmas.Skein.ChekhovFock
import Mathlib.Tactic.FinCases

/-!
# Tests of the values on corner arcs

* They are the values in the Elementary Cases of the quantum trace.
* In the triangle with three edges they are `w ^ (-ε₁ ε₂) Z (k+1) ^ ε₁ Z k ^ ε₂`, in either order
  of the factors, and zero for the states `(-, +)` only.
* They are balanced and obey Lê's relation for two arcs at one corner.
-/

noncomputable section

namespace Export.TriangleArcValueSanity

open Skein

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- The sides of the triangle with three edges. -/
abbrev tri : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The value is that of the Elementary Cases of the quantum trace. -/
theorem eq_cornerValue {F E : Type*} [Fintype F] (side : F → Fin 3 → E) (f : F) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    triangleArcValue w side f k ε₁ ε₂ = IsQuantumTrace.cornerValue w side f k ε₁ ε₂ :=
  rfl

/-- The arc with the states `(-, +)` is killed. -/
theorem minus_plus (k : Fin 3) : triangleArcValue w tri () k (-1) 1 = 0 := by
  simp [eq_cornerValue, IsQuantumTrace.cornerValue]

/-- The edge form of a triangle at two consecutive sides. -/
theorem edgeForm_tri (k : Fin 3) :
    Surface.edgeForm tri (Pi.single (k + 1) 1) (Pi.single k 1) = 1 := by
  rw [Surface.edgeForm_apply]
  fin_cases k <;> decide

/-- The formula of the source: `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, the first side being `k + 1`. -/
theorem eq_ordered_product (k : Fin 3) (ε₁ ε₂ : ℤˣ) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    triangleArcValue w tri () k ε₁ ε₂ =
      ((w ^ (-((ε₁ : ℤ) * ε₂)) : Rˣ) : R) •
        (((ChekhovFock.gen w tri (k + 1) ^ (ε₁ : ℤ) : (ChekhovFock R w tri)ˣ) :
            ChekhovFock R w tri) *
          ((ChekhovFock.gen w tri k ^ (ε₂ : ℤ) : (ChekhovFock R w tri)ˣ) :
            ChekhovFock R w tri)) := by
  have key : ChekhovFock.monomial (R := R) w tri
      (Pi.single (k + 1) (ε₁ : ℤ) + Pi.single k (ε₂ : ℤ)) = _ :=
    (ChekhovFock.monomial_single_add_single ..).trans (by rw [edgeForm_tri, mul_one])
  rw [eq_cornerValue, IsQuantumTrace.cornerValue, if_neg h]
  convert key

/-- Two arcs with the states `+, +`: `w⁻¹ Z₁ Z₂`. -/
theorem plus_plus (k : Fin 3) :
    triangleArcValue w tri () k 1 1 = ((w⁻¹ : Rˣ) : R) •
      ((ChekhovFock.gen w tri (k + 1) : ChekhovFock R w tri) * ChekhovFock.gen w tri k) := by
  rw [eq_ordered_product w k 1 1 (by decide)]
  simp

/-- The three other pairs of states do not give zero. -/
theorem ne_zero [Nontrivial R] (k : Fin 3) {ε₁ ε₂ : ℤˣ} (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    triangleArcValue w tri () k ε₁ ε₂ ≠ 0 := by
  rw [eq_cornerValue, IsQuantumTrace.cornerValue, if_neg h]
  exact ChekhovFock.monomial_ne_zero _ _ _

/-- The states `(+, -)` do not give zero. -/
theorem plus_minus_ne_zero [Nontrivial R] (k : Fin 3) : triangleArcValue w tri () k 1 (-1) ≠ 0 :=
  ne_zero w k (by decide)

/-- The values are balanced. -/
theorem mem_balanced (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    triangleArcValue w tri () k ε₁ ε₂ ∈ ChekhovFock.balanced (R := R) w tri :=
  IsQuantumTrace.cornerValue_mem_balanced _ _ _ Function.injective_id k ε₁ ε₂

/-- Relation (42) of Lê's presentation, with the order of the quantum trace. -/
theorem relation_same_corner (k : Fin 3) (ε ε' : ℤˣ) :
    triangleArcValue w tri () k 1 ε' * triangleArcValue w tri () k (-1) ε =
      ((w⁻¹ ^ 4 : Rˣ) : R) •
          (triangleArcValue w tri () k (-1) ε' * triangleArcValue w tri () k 1 ε) -
        algebraMap R (ChekhovFock R w tri)
          (((w⁻¹ ^ 5 : Rˣ) : R) * IsQuantumTrace.cupValue w ε ε') :=
  IsQuantumTrace.cornerValue_one_mul_cornerValue_neg_one _ _ _ Function.injective_id k ε ε'

end Export.TriangleArcValueSanity

end
