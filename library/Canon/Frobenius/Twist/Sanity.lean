/-
Tests for the twist of a commutative Frobenius algebra.
-/
import Canon.Frobenius.Twist
import Canon.Khovanov.RankTwoFrobenius

/-!
# Tests for the twist of a commutative Frobenius algebra

The twist by `1`, composition of twists, the pairing and the copairing, the twist of the rational
numbers by `2`, and the system over `R[X]/(X²)` that is a twist of the one with `ε 1 = 0`.
-/

namespace CommFrobAlgCat

open scoped TensorProduct QuadraticAlgebra

open Coalgebra

namespace TwistSanity

universe u v

variable {R : Type u} [CommRing R] (F : CommFrobAlgCat.{u, v} R)

/-- Property. Twisting by `1` changes neither the counit nor the comultiplication. -/
theorem twist_one (a : F.carrier) :
    (counit (R := R) (A := (F.twist 1).carrier) a : R) = counit (R := R) (A := F.carrier) a ∧
      comul (R := R) (A := (F.twist 1).carrier) a = comul (R := R) (A := F.carrier) a := by
  constructor
  · show counit ((1 : F.carrier) * a) = _
    rw [one_mul]
  · show comul (((1 : (F.carrier)ˣ)⁻¹ : (F.carrier)ˣ) * a) = _
    simp

/-- Property. Twisting by `y` and then by `z` is twisting by `y z`. -/
theorem twist_twist (y z : (F.carrier)ˣ) (a : F.carrier) :
    (counit (R := R) (A := ((F.twist y).twist z).carrier) a : R) =
        counit (R := R) (A := (F.twist (y * z)).carrier) a ∧
      comul (R := R) (A := ((F.twist y).twist z).carrier) a =
        comul (R := R) (A := (F.twist (y * z)).carrier) a := by
  constructor
  · show counit ((y : F.carrier) * ((z : F.carrier) * a)) =
      counit (((y * z : (F.carrier)ˣ) : F.carrier) * a)
    rw [Units.val_mul, mul_assoc]
  · show comul ((↑y⁻¹ : F.carrier) * ((↑z⁻¹ : F.carrier) * a)) =
      comul (((y * z)⁻¹ : (F.carrier)ˣ) * a : F.carrier)
    rw [mul_inv_rev, Units.val_mul, mul_assoc, mul_left_comm]

/-- Property. The pairing of the twist is the old pairing with `y` inserted, so its value on
`y⁻¹ a` and `b` is the old one on `a` and `b`; the copairing at `y` is the old one at `1`. -/
theorem pairing_twist (y : (F.carrier)ˣ) (a b : F.carrier) :
    (counit (R := R) (A := (F.twist y).carrier) ((↑y⁻¹ : F.carrier) * a * b) : R) =
        counit (R := R) (A := F.carrier) (a * b) ∧
      comul (R := R) (A := (F.twist y).carrier) (y : F.carrier) =
        comul (R := R) (A := F.carrier) 1 := by
  constructor
  · show counit ((y : F.carrier) * ((↑y⁻¹ : F.carrier) * a * b)) = _
    rw [mul_assoc, Units.mul_inv_cancel_left]
  · show comul ((↑y⁻¹ : F.carrier) * (y : F.carrier)) = _
    rw [Units.inv_mul]

/-- Value. The rational numbers with `ε = id`, twisted by `2`, have `ε 3 = 6`. -/
theorem twist_rat :
    letI := FrobeniusAlgebra.self ℚ
    ((counit (R := ℚ) (A := ((CommFrobAlgCat.of ℚ ℚ).twist
      (Units.mk0 (2 : ℚ) two_ne_zero)).carrier)) (3 : ℚ) : ℚ) = 6 := by
  show (2 : ℚ) * 3 = 6
  norm_num

/-- Link. The counit of the twist is `a ↦ ε (y a)`. -/
theorem counit_twist (y : (F.carrier)ˣ) (a : F.carrier) :
    (counit (R := R) (A := (F.twist y).carrier) a : R) =
      counit (R := R) (A := F.carrier) ((y : F.carrier) * a) :=
  rfl

/-- Link. The comultiplication of the twist is `a ↦ Δ (y⁻¹ a)`. -/
theorem comul_twist (y : (F.carrier)ˣ) (a : F.carrier) :
    comul (R := R) (A := (F.twist y).carrier) a =
      comul (R := R) (A := F.carrier) ((↑y⁻¹ : F.carrier) * a) :=
  rfl

/-- The element `1 - c X` of `R[X]/(X²)`, with inverse `1 + c X`. -/
def oneSubMul (c : R) : (QuadraticAlgebra R (0 : R) 0)ˣ :=
  ⟨⟨1, -c⟩, ⟨1, c⟩, by ext <;> simp, by ext <;> simp⟩

/-- Example. The twist of Khovanov's system on `R[X]/(X²)` by `1 - c X` is his system with
`ε 1 = -c`, `ε X = 1`, `Δ 1 = 1 ⊗ X + X ⊗ 1 + c X ⊗ X` and `Δ X = X ⊗ X`; for `c ≠ 0` it
differs from the system it comes from. -/
theorem twist_rankTwo (c : R) :
    let G := (KhovanovB.rankTwoFrobenius (0 : R) 0).twist (oneSubMul c)
    (counit (R := R) (A := G.carrier) (1 : QuadraticAlgebra R (0 : R) 0) : R) = -c ∧
      (counit (R := R) (A := G.carrier) (ω : QuadraticAlgebra R (0 : R) 0) : R) = 1 ∧
      comul (R := R) (A := G.carrier) (1 : QuadraticAlgebra R (0 : R) 0) =
        ((1 : QuadraticAlgebra R (0 : R) 0) ⊗ₜ[R] ω + ω ⊗ₜ[R] 1 + c • (ω ⊗ₜ[R] ω) :
          QuadraticAlgebra R (0 : R) 0 ⊗[R] QuadraticAlgebra R (0 : R) 0) ∧
      comul (R := R) (A := G.carrier) (ω : QuadraticAlgebra R (0 : R) 0) =
        ((ω : QuadraticAlgebra R (0 : R) 0) ⊗ₜ[R] ω :
          QuadraticAlgebra R (0 : R) 0 ⊗[R] QuadraticAlgebra R (0 : R) 0) := by
  intro G
  have hε : ∀ a : QuadraticAlgebra R (0 : R) 0, (counit (R := R) (A := G.carrier) a : R) =
      KhovanovB.rankTwoCounit 0 0 ((⟨1, -c⟩ : QuadraticAlgebra R (0 : R) 0) * a) :=
    fun a => counit_twist (KhovanovB.rankTwoFrobenius (0 : R) 0) (oneSubMul c) a
  have hΔ : ∀ a : QuadraticAlgebra R (0 : R) 0, comul (R := R) (A := G.carrier) a =
      KhovanovB.rankTwoComul 0 0 ((⟨1, c⟩ : QuadraticAlgebra R (0 : R) 0) * a) :=
    fun a => comul_twist (KhovanovB.rankTwoFrobenius (0 : R) 0) (oneSubMul c) a
  have h1 : ((⟨1, c⟩ : QuadraticAlgebra R (0 : R) 0) * 1) = 1 + c • ω := by ext <;> simp
  have h2 : ((⟨1, c⟩ : QuadraticAlgebra R (0 : R) 0) * ω) = ω := by ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hε 1).trans (by simp [KhovanovB.rankTwoCounit])
  · exact (hε ω).trans (by simp [KhovanovB.rankTwoCounit])
  · exact (hΔ 1).trans (by
      rw [h1, map_add, map_smul, KhovanovB.rankTwoComul_one, KhovanovB.rankTwoComul_omega]
      simp
      rfl)
  · exact (hΔ ω).trans (by
      rw [h2, KhovanovB.rankTwoComul_omega]
      simp
      rfl)

end TwistSanity

end CommFrobAlgCat
