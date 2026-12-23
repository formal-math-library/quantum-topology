/-
Semisimple Hopf algebras: proofs of the results on integrals, finiteness and the antipode.
-/
import Canon.Hopf.Semisimple.Statements
import Canon.Lemmas.RefHopf.Semisimple

/-!
# Semisimple Hopf algebras: proofs

* `Hopf.existsUnique_normalized_twoSidedIntegral_proved`: Maschke's theorem gives the integral.
* `Hopf.finiteDimensional_and_isInvolutory_of_isSemisimpleRing_proved`: Sweedler's finiteness
  argument and the theorem of Larson and Radford.
-/

open Coalgebra

namespace Hopf

/-- A semisimple Hopf algebra over an algebraically closed field of characteristic zero has
exactly one two-sided integral with counit `1`.

Route: existence is Maschke's theorem, `Hopf.exists_integral_of_isSemisimpleRing`; uniqueness is
the product of the two integrals. -/
theorem existsUnique_normalized_twoSidedIntegral_proved
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] :
    ∃! Λ : H, IsLeftIntegral K Λ ∧ IsRightIntegral K Λ ∧ counit (R := K) Λ = 1 := by
  obtain ⟨Λ, hl, hr, h1⟩ := exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom K H)
  refine ⟨Λ, ⟨hl, hr, h1⟩, fun Λ' h' => ?_⟩
  obtain ⟨-, hr', h1'⟩ := h'
  have e := hl Λ'
  rw [Bialgebra.counitAlgHom_apply, h1', one_smul, hr' Λ] at e
  simpa [show counit (R := K) Λ = 1 from h1] using e

/-- A semisimple Hopf algebra has finite dimension; in characteristic zero over an algebraically
closed field its dual algebra is semisimple and its antipode is an involution.

Route: finite dimension is Sweedler's argument with the tensor `∑ Λ₁ ⊗ S Λ₂` of an integral of
counit one (`Hopf.finiteDimensional_of_isSemisimpleRing`); the theorem of Larson and Radford is
`Hopf.isInvolutory_of_isSemisimpleRing`, and the dual algebra is semisimple because it has an
integral of counit one (`Hopf.isSemisimpleRing_dual_of_isSemisimpleRing`). -/
theorem finiteDimensional_and_isInvolutory_of_isSemisimpleRing_proved
    {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H] :
    FiniteDimensional K H ∧
      (IsAlgClosed K → CharZero K →
        IsSemisimpleRing (WithConv (H →ₗ[K] K)) ∧ IsInvolutory K H) := by
  have hH := finiteDimensional_of_isSemisimpleRing K H
  exact ⟨hH, fun _ _ => ⟨isSemisimpleRing_dual_of_isSemisimpleRing,
    isInvolutory_of_isSemisimpleRing K H⟩⟩

end Hopf
