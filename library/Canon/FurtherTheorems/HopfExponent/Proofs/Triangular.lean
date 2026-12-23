/-
The exponent of a semisimple triangular Hopf algebra over any field of characteristic zero: proof.
-/
import Canon.FurtherTheorems.HopfExponent.Statements
import Canon.RingTheory.HopfAlgebra.TwistedExponent.Proofs
import Canon.StandardForms.HopfExponent.Proofs

/-!
# The exponent of a semisimple triangular Hopf algebra

The antipode is an involution, so the exponent of Etingof and Gelaki is the least positive index
of a trivial Sweedler power, which divides the dimension in the triangular case.
-/

open TensorProduct

namespace FurtherTheorems

/-- Over a field of characteristic zero the exponent of a semisimple triangular Hopf algebra of
finite dimension is finite and divides the dimension.

Route: departs from the published proof, which passes to the algebraic closure and twists the Hopf
algebra into a group algebra. The divisibility for the Sweedler powers without twists is
`StandardForms.HopfExponent.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_proved`, a
dimension count with invariant forms in the transmuted coalgebra. The cited theorem of
Larson–Radford, that the antipode is an involution, is
`StandardForms.HopfExponent.isInvolutory_of_isSemisimpleRing`; by
`Hopf.twistedExponent_eq_exponent_of_antipode_sq_proved` it removes the twists. -/
theorem exponent_dvd_finrank_of_isTriangular_proved {k H : Type*} [Field k] [CharZero k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] (R : H ⊗[k] H)
    (hR : Hopf.IsTriangular k R) :
    ∃ hS : Function.Bijective (HopfAlgebra.antipode k : H → H),
      0 < Hopf.twistedExponent k H hS ∧
        Hopf.twistedExponent k H hS = Hopf.exponent k H ∧
        Hopf.twistedExponent k H hS ∣ Module.finrank k H := by
  have hinv := StandardForms.HopfExponent.isInvolutory_of_isSemisimpleRing k H
  have hS : Function.Bijective (HopfAlgebra.antipode k : H → H) :=
    Function.bijective_iff_has_inverse.2 ⟨_, hinv, hinv⟩
  have he := (Hopf.twistedExponent_eq_exponent_of_antipode_sq_proved (LinearMap.ext hinv) hS).1
  obtain ⟨-, hdvd⟩ :=
    StandardForms.HopfExponent.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_proved R hR
  rw [← he] at hdvd
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  exact ⟨hS, Nat.pos_of_dvd_of_pos hdvd Module.finrank_pos, he, hdvd⟩

end FurtherTheorems
