import Canon.Algebra.Lie.HomToAssociative
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

namespace LinearMap

universe u v w

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} {𝔫 : Type v} {B : Type w} [CommRing A] [LieRing 𝔫] [LieAlgebra A 𝔫]
  [Ring B] [Algebra A B]

/-- The second form of the definition: `φ` is a Lie homomorphism exactly when it is the linear
map of a Lie algebra map into `B` with the commutator bracket. -/
theorem isLieHom_iff_exists_lieHom (φ : 𝔫 →ₗ[A] B) :
    φ.IsLieHom ↔ ∃ ψ : 𝔫 →ₗ⁅A⁆ B, (ψ : 𝔫 →ₗ[A] B) = φ :=
  ⟨fun h => ⟨{ φ with map_lie' := fun {x y} => h x y }, rfl⟩, by
    rintro ⟨ψ, rfl⟩ x y
    exact ψ.map_lie x y⟩

/-- Every Lie algebra map into the commutator Lie algebra of `B` is a Lie homomorphism. -/
theorem isLieHom_coe_lieHom (ψ : 𝔫 →ₗ⁅A⁆ B) : (ψ : 𝔫 →ₗ[A] B).IsLieHom :=
  fun x y => ψ.map_lie x y

/-- The canonical map of a Lie algebra into its universal enveloping algebra is a Lie
homomorphism. -/
theorem isLieHom_universalEnvelopingAlgebra_ι :
    (UniversalEnvelopingAlgebra.ι A : 𝔫 →ₗ⁅A⁆ UniversalEnvelopingAlgebra A 𝔫).toLinearMap.IsLieHom :=
  fun x y => (UniversalEnvelopingAlgebra.ι A).map_lie x y

/-- The universal property: the Lie homomorphisms `𝔫 → B` are exactly the restrictions along `ι`
of the algebra maps `U(𝔫) → B`. -/
theorem isLieHom_iff_exists_algHom (φ : 𝔫 →ₗ[A] B) :
    φ.IsLieHom ↔ ∃ F : UniversalEnvelopingAlgebra A 𝔫 →ₐ[A] B,
      ∀ x, F (UniversalEnvelopingAlgebra.ι A x) = φ x := by
  constructor
  · intro h
    obtain ⟨ψ, rfl⟩ := (isLieHom_iff_exists_lieHom φ).1 h
    exact ⟨UniversalEnvelopingAlgebra.lift A ψ, fun x => UniversalEnvelopingAlgebra.lift_ι_apply A ψ x⟩
  · rintro ⟨F, hF⟩ x y
    rw [← hF, ← hF, ← hF, (UniversalEnvelopingAlgebra.ι A).map_lie,
      LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

/-- The identity of an associative algebra, with the commutator as bracket, is a Lie
homomorphism. -/
theorem isLieHom_id : (LinearMap.id : B →ₗ[A] B).IsLieHom :=
  fun _ _ => rfl

/-- An algebra map, seen as a linear map between commutator Lie algebras, is a Lie
homomorphism. -/
theorem isLieHom_algHom {C : Type w} [Ring C] [Algebra A C] (f : B →ₐ[A] C) :
    (f.toLinearMap : B →ₗ[A] C).IsLieHom := fun x y => by
  simp only [AlgHom.toLinearMap_apply, LieRing.of_associative_ring_bracket, map_sub, map_mul]

end

section

variable {A : Type u} {𝔫 : Type v} {B : Type w} [CommRing A] [LieRing 𝔫] [LieAlgebra A 𝔫]
  [Ring B] [Algebra A B]

/-- Following a Lie homomorphism by an algebra map gives a Lie homomorphism. -/
theorem IsLieHom.algHom_comp {C : Type w} [Ring C] [Algebra A C] {φ : 𝔫 →ₗ[A] B}
    (h : φ.IsLieHom) (f : B →ₐ[A] C) : (f.toLinearMap ∘ₗ φ).IsLieHom := fun x y => by
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h x y, map_sub, map_mul]

/-- Preceding a Lie homomorphism by a Lie algebra map gives a Lie homomorphism. -/
theorem IsLieHom.comp_lieHom {𝔪 : Type v} [LieRing 𝔪] [LieAlgebra A 𝔪] {φ : 𝔫 →ₗ[A] B}
    (h : φ.IsLieHom) (g : 𝔪 →ₗ⁅A⁆ 𝔫) : (φ ∘ₗ (g : 𝔪 →ₗ[A] 𝔫)).IsLieHom := fun x y => by
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie, h (g x) (g y)]

/-- On an abelian Lie algebra a linear map is a Lie homomorphism exactly when its values
commute. -/
theorem isLieHom_iff_commute_of_isLieAbelian [IsLieAbelian 𝔫] (φ : 𝔫 →ₗ[A] B) :
    φ.IsLieHom ↔ ∀ x y : 𝔫, Commute (φ x) (φ y) := by
  refine forall₂_congr fun x y => ?_
  rw [trivial_lie_zero, map_zero, eq_comm, sub_eq_zero]
  rfl

/-- The zero map is a Lie homomorphism. -/
theorem isLieHom_zero : (0 : 𝔫 →ₗ[A] B).IsLieHom := fun x y => by
  simp only [LinearMap.zero_apply, mul_zero, sub_zero]

/-- A Lie homomorphism into a commutative algebra kills every bracket. -/
theorem IsLieHom.apply_lie_eq_zero {C : Type w} [CommRing C] [Algebra A C] {φ : 𝔫 →ₗ[A] C}
    (h : φ.IsLieHom) (x y : 𝔫) : φ ⁅x, y⁆ = 0 := by
  rw [h x y, mul_comm, sub_self]

end

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The transpose of `2 × 2` rational matrices reverses products, so it is not a Lie
homomorphism of the commutator Lie algebra into the matrix algebra. -/
theorem not_isLieHom_transpose :
    ¬ ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap :
      Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).IsLieHom := by
  intro h
  have key := congrFun (congrFun (h !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
  change (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] :
      Matrix (Fin 2) (Fin 2) ℚ).transpose 0 0 =
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose *
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose -
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose *
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose) 0 0 at key
  simp [Matrix.mul_apply, Fin.sum_univ_two] at key
  norm_num at key

/-- The negative transpose of `2 × 2` rational matrices is a Lie homomorphism. -/
theorem isLieHom_neg_transpose :
    (-(Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap :
      Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).IsLieHom := fun x y => by
  change -(x * y - y * x).transpose =
    (-x.transpose) * (-y.transpose) - (-y.transpose) * (-x.transpose)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg, neg_mul_neg,
    neg_sub]

end

end LinearMap
