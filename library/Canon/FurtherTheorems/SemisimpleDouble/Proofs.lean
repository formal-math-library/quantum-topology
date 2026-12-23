/-
Irreducible representations of the Drinfeld double of a semisimple Hopf algebra: proof.
-/
import Canon.FurtherTheorems.SemisimpleDouble.Statements
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs

/-!
# Irreducible representations of the Drinfeld double: proof

* `FurtherTheorems.SemisimpleDouble.finrank_dvd_of_isSimpleModule_proved`: the square of the dimension
  of a simple module of the double divides the dimension of the double, which is a square.
-/

namespace FurtherTheorems.SemisimpleDouble

open Module

universe u v w

/-- Proof of `FurtherTheorems.SemisimpleDouble.finrank_dvd_of_isSimpleModule`.

Route: the dimension of the double is `Hopf.DrinfeldDouble.finrank_eq_sq`; the divisibility is
`HopfAlgebra.finrank_simple_drinfeldDouble_dvd`.  As in the published proof, the double is
semisimple (`Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory`, with
`Hopf.isInvolutory_of_isSemisimpleRing` of Larson and Radford) and factorizable
(`Hopf.DrinfeldDouble.isFactorizable_rMatrix`, Drinfeld), and `(dim H) ^ 2 / (dim V) ^ 2` is an
algebraic integer (`Hopf.IsFactorizable.sq_finrank_dvd`).  Departures: the last step does not pass
through the modular category of modules and the Verlinde formula; the Drinfeld map is applied to
trace forms instead. -/
theorem finrank_dvd_of_isSimpleModule_proved
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] :
    finrank k (Hopf.DrinfeldDouble k H) = finrank k H ^ 2 ∧
      ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module (Hopf.DrinfeldDouble k H) V]
        [@IsScalarTower k (Hopf.DrinfeldDouble k H) V
          (@Algebra.toSMul k (Hopf.DrinfeldDouble k H) _
            (@Ring.toSemiring (Hopf.DrinfeldDouble k H) inferInstance) inferInstance) _ _],
        IsSimpleModule (Hopf.DrinfeldDouble k H) V → finrank k V ∣ finrank k H :=
  ⟨Hopf.DrinfeldDouble.finrank_eq_sq k H,
    fun V _ _ _ _ => HopfAlgebra.finrank_simple_drinfeldDouble_dvd k H V⟩

end FurtherTheorems.SemisimpleDouble
