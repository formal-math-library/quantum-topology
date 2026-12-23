/-
A reduced algebra of a field theory is semisimple.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra

/-!
# Semisimplicity of reduced algebras of theories

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.exists_semisimpleAlgebra_of_reduced`: a unital commutative
  associative
  product of a theory over a field without square zero elements gives a semisimple algebra.
-/

universe x

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

variable {k : Type x} [Field k] (Z : TQFT 3 (ModuleCat.{x} k)) {Y : ClosedOrientedManifold 3}
  {w₀ : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y} {p : Y ⊗ Y ⟶ Y}

/-- A unital commutative associative product of a theory in which elements of square zero act
by zero gives a semisimple algebra. -/
theorem exists_semisimpleAlgebra_of_reduced
    (hunit : w₀ ▷ Y ≫ p = (λ_ Y).hom) (hcomm : (β_ Y Y).hom ≫ p = p)
    (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p)
    (hsq : ∀ a, (∀ b, product Z p a (product Z p a b) = 0) → ∀ b, product Z p a b = 0) :
    ∃ (R : Type x) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map w₀).hom (1 : k)) = 1 ∧
        (∀ a b : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫ Z.map p).hom (a ⊗ₜ[k] b)) = φ a * φ b) ∧
        IsSemisimpleRing R := by
  have hone : ∀ b : Z.obj Y, product Z p (vector Z w₀) b = b := product_vector_left Z w₀ p hunit
  have hcm : ∀ a b : Z.obj Y, product Z p a b = product Z p b a := product_comm Z p hcomm
  let iR : CommRing (Z.obj Y) :=
    { (inferInstance : AddCommGroup (Z.obj Y)) with
      mul := fun a b => product Z p a b
      one := vector Z w₀
      left_distrib := fun a b c => map_add (product Z p a) b c
      right_distrib := fun a b c => LinearMap.map_add₂ (product Z p) a b c
      zero_mul := fun a => LinearMap.map_zero₂ (product Z p) a
      mul_zero := fun a => map_zero (product Z p a)
      mul_assoc := fun a b c =>
        (product_rotate Z p hrot b c a).trans (hcm (product Z p b c) a)
      one_mul := hone
      mul_one := fun a => (hcm a _).trans (hone a)
      mul_comm := hcm }
  let iA : Algebra k (Z.obj Y) :=
    Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (product Z p) r a b)
      fun r a b => map_smul (product Z p a) r b
  refine ⟨Z.obj Y, iR, iA, LinearEquiv.refl k _, rfl, fun a b => rfl, ?_⟩
  have : Module.Finite k (Z.obj Y) := TQFT.finite_obj Z Y
  have : IsArtinianRing (Z.obj Y) := isArtinian_of_tower k inferInstance
  have hred : IsReduced (Z.obj Y) :=
    (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => by
      have h := hsq a (fun b => by
        show a * (a * b) = 0
        rw [← mul_assoc, ← pow_two, ha, zero_mul]) 1
      exact (mul_one a).symm.trans h
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end HandleCalculus.RoundAlgebra

end BordismB
