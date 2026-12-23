/-
The exponent of Etingof and Gelaki of an involutory Hopf algebra: proof.
-/
import Canon.Agreement.Hopf.ExponentEGAgrees.Statements
import Canon.Lemmas.Agreement.Hopf.IterComulProd
import Mathlib.Tactic.Common

/-!
# The exponent of Etingof and Gelaki of an involutory Hopf algebra: proof

For an involutory antipode the twist by the powers of its inverse square is trivial, so that the
twisted Sweedler powers are the Sweedler powers.
-/

open Coalgebra WithConv

namespace RefAgreement.Hopf

/-- An inverse of an involutory antipode has trivial even powers. -/
theorem inverse_antipode_pow_two_mul {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    (hinv : _root_.Hopf.IsInvolutory k H)
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) (i : ℕ) :
    ((LinearEquiv.ofBijective (HopfAlgebra.antipode k (A := H)) hS).symm.toLinearMap ^ (2 * i) :
      H →ₗ[k] H) = LinearMap.id := by
  have h2 : ((LinearEquiv.ofBijective (HopfAlgebra.antipode k (A := H)) hS).symm.toLinearMap ^ 2 :
      H →ₗ[k] H) = 1 := by
    ext x
    rw [pow_two, Module.End.mul_apply, Module.End.one_apply]
    simp only [LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
    exact (hinv x).symm
  rw [pow_mul, h2, one_pow]
  rfl

/-- Multiplication after the iterated comultiplication is the Sweedler power. -/
theorem lift_comp_iterComul_eq_sweedlerPower {k H : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] (n : ℕ) :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k n H) ∘ₗ iterComul k H n =
      _root_.Hopf.sweedlerPower k H n :=
  (sweedlerPower_eq_lift_comp_iterComul n).symm

/-- For an involutory antipode the twisted Sweedler powers are the Sweedler powers. -/
theorem twistedSweedlerPower_eq_sweedlerPower {k H : Type*} [CommSemiring k] [Semiring H]
    [HopfAlgebra k H] (hinv : _root_.Hopf.IsInvolutory k H)
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) (n : ℕ) :
    twistedSweedlerPower k H hS n = _root_.Hopf.sweedlerPower k H n := by
  simp only [twistedSweedlerPower, inverse_antipode_pow_two_mul hinv hS, PiTensorProduct.map_id,
    LinearMap.id_comp, lift_comp_iterComul_eq_sweedlerPower]

/-- For an involutory Hopf algebra the exponent of Etingof and Gelaki is the least positive `n`
for which the product of `n` factors after the iterated comultiplication is `η ∘ ε`, and in the
semisimple case over an algebraically closed field of characteristic zero it is the exponent of
Kashina, Sommerhäuser and Zhu.

Route: the source asserts both parts without proof; the twist is trivial by
`RefAgreement.Hopf.twistedSweedlerPower_eq_sweedlerPower`, and the product after the iterated
comultiplication is the Sweedler power by `RefAgreement.sweedlerPower_eq_lift_comp_iterComul`,
after which both exponents are least elements of the same set. Departure: the argument uses
neither semisimplicity nor the hypotheses on the field. -/
theorem exponentEG_eq_of_isInvolutory_proved
    {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (hinv : _root_.Hopf.IsInvolutory k H)
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    exponentEG k H hS =
        sInf {n : ℕ | 1 ≤ n ∧
          PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k n H) ∘ₗ iterComul k H n =
            Algebra.linearMap k H ∘ₗ counit} ∧
      (IsAlgClosed k → CharZero k → IsSemisimpleRing H →
        exponentEG k H hS = _root_.Hopf.exponent k H) := by
  simp only [exponentEG, twistedSweedlerPower_eq_sweedlerPower hinv hS,
    lift_comp_iterComul_eq_sweedlerPower]
  refine ⟨?_, fun _ _ _ => rfl⟩
  simp [LinearMap.ext_iff, Algebra.algebraMap_eq_smul_one, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

end RefAgreement.Hopf
