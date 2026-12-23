/-
The exponent of a semisimple and cosemisimple Hopf algebra over any field: proof.
-/
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.FurtherTheorems.HopfExponent.CubeBound
import Canon.FurtherTheorems.HopfExponent.Statements
import Canon.RingTheory.HopfAlgebra.TwistedExponent.Proofs

/-!
# The exponent of a semisimple and cosemisimple Hopf algebra

The antipode is an involution and the Sweedler power with index the cube of the dimension is
trivial: in characteristic zero by the Drinfeld element of the double, in positive characteristic
by lifting the Hopf algebra to the Witt vectors.
-/

open Coalgebra WithConv

namespace FurtherTheorems

/-- Over any field the exponent of a semisimple and cosemisimple Hopf algebra of finite dimension
is finite and divides the cube of the dimension, and the antipode is an involution.

Route: as published, the field is replaced by its algebraic closure
(`HopfExponent.convPow_id_finrank_cube`), and in characteristic zero the Drinfeld element of the
double has order dividing the cube of the dimension (`Hopf.convPow_id_finrank_cube`): its
determinants are `Hopf.DrinfeldDouble.det_apply_drinfeldElement_pow_sq`, the double is semisimple by
`Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory` (Radford), and the dimensions of its simple
modules divide that of `H` by `Hopf.IsFactorizable.sq_finrank_dvd` (Etingof–Gelaki). That the
antipode is an involution is `HopfExponent.isInvolutory` (Larson–Radford in characteristic zero,
Etingof–Gelaki in positive characteristic). Departure: in positive characteristic the divisibility
of the dimensions is not used; the Hopf algebra is lifted to characteristic zero
(`StandardForms.FrobeniusSchur.exists_charZero_lift`, Etingof–Gelaki) and the trivial Sweedler power
is reduced. -/
theorem exponent_dvd_finrank_cube_proved {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] (hH : HandleCalculus.IsCosemisimple k H) :
    (∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = h) ∧
      ∃ hS : Function.Bijective (HopfAlgebra.antipode k : H → H),
        0 < Hopf.twistedExponent k H hS ∧
          Hopf.twistedExponent k H hS = Hopf.exponent k H ∧
          Hopf.twistedExponent k H hS ∣ Module.finrank k H ^ 3 := by
  have := HandleCalculus.Coalg.isSemisimpleRing_dual_iff.2 hH
  obtain ⟨φ, hφ, hφ1⟩ :=
    StandardForms.FrobeniusSchur.exists_integralOn_of_isSemisimpleRing_dual (k := k) (H := H)
  have hinv := HopfExponent.isInvolutory hφ hφ1
  have hS : Function.Bijective (HopfAlgebra.antipode k : H → H) :=
    Function.bijective_iff_has_inverse.2 ⟨_, hinv, hinv⟩
  have he := (Hopf.twistedExponent_eq_exponent_of_antipode_sq_proved (LinearMap.ext hinv) hS).1
  have hdvd : Hopf.twistedExponent k H hS ∣ Module.finrank k H ^ 3 := by
    rw [he, Hopf.exponent]
    simp only [Hopf.sweedlerPower]
    rw [Hopf.sInf_convPow_id_eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one (HopfExponent.convPow_id_finrank_cube hφ hφ1)
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  exact ⟨hinv, hS, Nat.pos_of_dvd_of_pos hdvd (pow_pos Module.finrank_pos 3), he, hdvd⟩

end FurtherTheorems
