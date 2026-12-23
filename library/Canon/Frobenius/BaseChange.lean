/-
Base change of commutative Frobenius algebras.
-/
import Canon.Frobenius.Category
import Canon.Lemmas.Frobenius.Basic
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of commutative Frobenius algebras

A homomorphism `ψ : R → S` of commutative rings carries a commutative Frobenius algebra over `R`
to one over `S`, on the tensor product `S ⊗[R] A`.

## Main definitions

* `CommFrobAlgCat.baseChange ψ F`: the Frobenius algebra `S ⊗[R] F` over `S`.
-/

universe u u' v

namespace CommFrobAlgCat

open scoped TensorProduct

open Coalgebra

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S]

/-- The extension of the scalars of a commutative Frobenius algebra satisfies the Frobenius
law. -/
theorem baseChange_frobenius [Algebra R S] (F : CommFrobAlgCat.{u, v} R) :
    FrobeniusAlgebra S (S ⊗[R] F.carrier) := by
  have hs : ∀ r s : S, (1 : S) ⊗ₜ[S] (r * s) = r ⊗ₜ[S] s := fun r s => by
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  refine FrobeniusAlgebra.of_comul_mul (fun u v => ?_) (fun u v => ?_)
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul s b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comul_tmul,
          TensorProduct.comul_tmul, FrobeniusAlgebra.comul_mul_eq_tmul_one_mul (R := R) a b,
          CommSemiring.comul_apply, CommSemiring.comul_apply, hs]
        induction (comul b : F.carrier ⊗[R] F.carrier) using TensorProduct.induction_on with
        | zero => simp
        | tmul x z =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
            Algebra.TensorProduct.one_def, mul_one]
        | add t₁ t₂ h₁ h₂ => simp only [mul_add, TensorProduct.tmul_add, map_add, h₁, h₂]
      | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, TensorProduct.add_tmul, add_mul]
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r a =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comul_tmul,
          TensorProduct.comul_tmul, FrobeniusAlgebra.comul_mul_eq_mul_one_tmul (R := R) a b,
          CommSemiring.comul_apply, CommSemiring.comul_apply]
        induction (comul a : F.carrier ⊗[R] F.carrier) using TensorProduct.induction_on with
        | zero => simp
        | tmul x z =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
            Algebra.TensorProduct.one_def]
        | add t₁ t₂ h₁ h₂ => simp only [add_mul, TensorProduct.tmul_add, map_add, h₁, h₂]
      | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
    | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, TensorProduct.tmul_add, mul_add]

/-- The base change of the commutative Frobenius algebra `F` over `R` along the homomorphism
`ψ : R → S` of commutative rings: the `S`-algebra `S ⊗[R] F`, with the counit and the
comultiplication obtained from those of `F` by tensoring with the identity of `S`, that is
`ε (s ⊗ a) = s ψ (ε a)` and, for `Δ a = ∑ a' ⊗ a''`, `Δ (s ⊗ a) = ∑ (1 ⊗ a') ⊗ (s ⊗ a'')`.

See more: khovanov-link-homology-frobenius p.2
Convention: the scalars stand on the left, `S ⊗[R] F`, where the source writes them on the right; the structure of coalgebra is Mathlib's one on the tensor product of the coalgebras `S` over `S` and `F` over `R`. -/
noncomputable def baseChange (ψ : R →+* S) (F : CommFrobAlgCat.{u, v} R) :
    CommFrobAlgCat.{u', max u' v} S :=
  letI := ψ.toAlgebra
  { carrier := S ⊗[R] F.carrier
    frobenius := baseChange_frobenius F }

end CommFrobAlgCat
