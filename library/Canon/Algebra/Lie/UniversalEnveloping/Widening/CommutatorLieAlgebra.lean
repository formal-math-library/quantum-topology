import Canon.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Matrix.Basis

universe u v

namespace UniversalEnvelopingWidening.CommutatorLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Under the source's hypothesis (`A` a `ℚ`-algebra, `B` an associative unital `A`-algebra) the
library's `L(B)` is the printed one: its bracket is `h₁ h₂ - h₂ h₁`, its additive group is that of
`B` and its `A`-module structure is that of the algebra `B`. -/
theorem printed (A : Type u) (B : Type v) [CommRing A] [Algebra ℚ A] [Ring B] [Algebra A B] :
    (∀ h₁ h₂ : B, ⁅h₁, h₂⁆ = h₁ * h₂ - h₂ * h₁) ∧
      (LieRing.ofAssociativeRing : LieRing B).toAddCommGroup = Ring.toAddCommGroup ∧
      (LieAlgebra.ofAssociativeAlgebra : LieAlgebra A B).toModule = Algebra.toModule :=
  ⟨LieRing.of_associative_ring_bracket, rfl, rfl⟩

/-- Outside the source's case: `ℤ` is no `ℚ`-algebra, and over `ℤ` the commutator Lie algebra
of `gl₂(ℤ)` has `⁅E₁₂, E₂₁⁆ = E₁₁ - E₂₂` on the `ℤ`-module of the algebra `gl₂(ℤ)`. -/
theorem outside_int :
    IsEmpty (Algebra ℚ ℤ) ∧
      ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ), Matrix.single 1 0 1⁆ =
        (Matrix.single 0 0 1 - Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (LieAlgebra.ofAssociativeAlgebra : LieAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ)).toModule =
        Algebra.toModule := by
  refine ⟨⟨fun _ => ?_⟩, ?_, rfl⟩
  · have h := map_mul (algebraMap ℚ ℤ) (2 : ℚ)⁻¹ 2
    rw [inv_mul_cancel₀ two_ne_zero, map_one, map_ofNat] at h
    omega
  · rw [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]

end UniversalEnvelopingWidening.CommutatorLieAlgebra
