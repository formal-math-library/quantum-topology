/-
Twisting a commutative Frobenius algebra by a unit.
-/
import Canon.Frobenius.Category
import Canon.Lemmas.Frobenius.Basic

/-!
# Twists of commutative Frobenius algebras

An invertible element `y` of a commutative Frobenius algebra `A` gives a second Frobenius
structure on the algebra `A`, with counit `a ↦ ε (y a)` and comultiplication `a ↦ Δ (y⁻¹ a)`.

## Main definitions

* `CommFrobAlgCat.twist F y`: the twisted commutative Frobenius algebra.
-/

universe u v

namespace CommFrobAlgCat

open scoped TensorProduct

open Coalgebra

variable {R : Type u} [CommRing R] (F : CommFrobAlgCat.{u, v} R) (y : (F.carrier)ˣ)

/-- The counit and the comultiplication twisted by a unit form a coalgebra. -/
noncomputable abbrev twistCoalgebra : Coalgebra R F.carrier where
  comul := (comul : F.carrier →ₗ[R] F.carrier ⊗[R] F.carrier) ∘ₗ
    LinearMap.mulLeft R (↑y⁻¹ : F.carrier)
  counit := (counit : F.carrier →ₗ[R] R) ∘ₗ LinearMap.mulLeft R (y : F.carrier)
  coassoc := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_comp,
      LinearMap.lTensor_comp, LinearMap.mulLeft_apply]
    rw [← FrobeniusAlgebra.comul_mul_eq_mulLeft]
    have hr : ∀ b, (LinearMap.mulLeft R (↑y⁻¹ : F.carrier)).lTensor F.carrier (comul b) =
        comul (↑y⁻¹ * b) := fun b => by
      rw [mul_comm, FrobeniusAlgebra.comul_mul_eq_mulRight]
      congr 2
      exact LinearMap.ext fun x => mul_comm _ _
    rw [hr]
    exact Coalgebra.coassoc_apply _
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.rTensor_comp, LinearMap.mulLeft_apply]
    rw [← FrobeniusAlgebra.comul_mul_eq_mulLeft, Units.mul_inv_cancel_left]
    exact Coalgebra.rTensor_counit_comul a
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.mulLeft_apply]
    have hr : ∀ b, (LinearMap.mulLeft R (y : F.carrier)).lTensor F.carrier (comul b) =
        comul ((y : F.carrier) * b) := fun b => by
      rw [mul_comm, FrobeniusAlgebra.comul_mul_eq_mulRight]
      congr 2
      exact LinearMap.ext fun x => mul_comm _ _
    rw [hr, Units.mul_inv_cancel_left]
    exact Coalgebra.lTensor_counit_comul a

/-- The twisted coalgebra satisfies the Frobenius law. -/
theorem twistCoalgebra_frobenius :
    @FrobeniusAlgebra R F.carrier _ _ _ (twistCoalgebra F y) := by
  refine @FrobeniusAlgebra.of_comul_mul R F.carrier _ _ _ (twistCoalgebra F y)
    (fun a b => ?_) fun a b => ?_
  · show comul ((↑y⁻¹ : F.carrier) * (a * b)) = _ * comul ((↑y⁻¹ : F.carrier) * b)
    rw [mul_left_comm, FrobeniusAlgebra.comul_mul_eq_tmul_one_mul]
  · show comul ((↑y⁻¹ : F.carrier) * (a * b)) = comul ((↑y⁻¹ : F.carrier) * a) * _
    rw [← mul_assoc, FrobeniusAlgebra.comul_mul_eq_mul_one_tmul]

/-- The twist of the commutative Frobenius algebra `F` over `R` by an invertible element `y` of
`F`: the same ring and the same `R`-algebra, with the counit `a ↦ ε (y a)` and the comultiplication
`a ↦ Δ (y⁻¹ a)`.

See more: khovanov-link-homology-frobenius p.2 -/
noncomputable def twist : CommFrobAlgCat.{u, v} R :=
  letI := twistCoalgebra F y
  { carrier := F.carrier
    frobenius := twistCoalgebra_frobenius F y }

end CommFrobAlgCat
