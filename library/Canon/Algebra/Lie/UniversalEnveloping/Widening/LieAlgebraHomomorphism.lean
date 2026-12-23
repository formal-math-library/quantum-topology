import Canon.Algebra.Lie.UniversalEnveloping

universe u v w

namespace UniversalEnvelopingWidening.LieAlgebraHomomorphism

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Under the source's hypothesis (`A` a `ℚ`-algebra) an `A`-module homomorphism `φ : 𝔫 → B`
underlies a `LieHom` `𝔫 →ₗ⁅A⁆ B` into `L(B)` iff `φ [x, y] = φ x φ y - φ y φ x` for all `x, y`. -/
theorem printed {A : Type u} {N : Type v} {B : Type w} [CommRing A] [Algebra ℚ A] [LieRing N]
    [LieAlgebra A N] [Ring B] [Algebra A B] (φ : N →ₗ[A] B) :
    (∃ ψ : N →ₗ⁅A⁆ B, (ψ : N →ₗ[A] B) = φ) ↔
      ∀ x y : N, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x := by
  constructor
  · rintro ⟨ψ, rfl⟩ x y
    exact (ψ.map_lie x y).trans (LieRing.of_associative_ring_bracket _ _)
  · intro h
    exact ⟨{ φ with map_lie' := fun {x y} => h x y }, rfl⟩

/-- Outside the source's case: `ℤ` is no `ℚ`-algebra, and over `ℤ` the map `x ↦ -xᵀ` is a Lie
homomorphism `gl₂(ℤ) → L(gl₂(ℤ))`. -/
theorem outside_int :
    IsEmpty (Algebra ℚ ℤ) ∧
      ∃ ψ : Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆ Matrix (Fin 2) (Fin 2) ℤ, ∀ x, ψ x = -x.transpose := by
  refine ⟨⟨fun _ => ?_⟩, ?_⟩
  · have h := map_mul (algebraMap ℚ ℤ) (2 : ℚ)⁻¹ 2
    rw [inv_mul_cancel₀ two_ne_zero, map_one, map_ofNat] at h
    omega
  refine ⟨{ toFun := fun x => -x.transpose
            map_add' := ?_
            map_smul' := ?_
            map_lie' := ?_ }, fun _ => rfl⟩
  · intro x y
    rw [Matrix.transpose_add, neg_add]
  · intro c x
    rw [Matrix.transpose_smul, smul_neg, RingHom.id_apply]
  · intro x y
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg, neg_mul_neg,
      neg_sub]

end UniversalEnvelopingWidening.LieAlgebraHomomorphism
