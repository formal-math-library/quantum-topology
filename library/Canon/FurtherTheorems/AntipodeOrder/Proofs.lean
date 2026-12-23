/-
The order of the antipode of a finite-dimensional Hopf algebra: proof.
-/
import Canon.Lemmas.Hopf.RadfordOrder
import Canon.FurtherTheorems.AntipodeOrder.Statements

/-!
# The order of the antipode: proof

* `FurtherTheorems.antipode_iterate_four_mul_finrank_proved`: the order of the antipode of a
  finite-dimensional Hopf algebra `H` divides `4 * dim H`.
-/

universe u v

namespace FurtherTheorems

/-- The order of the antipode of a finite-dimensional Hopf algebra `H` divides `4 * dim H`.

Route: As in the source, from Radford's formula for the fourth power of the antipode and the
orders of the two distinguished group-like elements, which divide the dimension by the theorem of
Nichols and Zoeller. Radford's formula is `Hopf.antipode_fourth_of_leftIntegralOn`, iterated in
`Hopf.antipode_iterate_four_mul_eq_id`; the theorem of Nichols and Zoeller is
`HopfAlgebra.IsHopfSubalgebra.finrank_dvd_finrank`, and the two orders are
`Hopf.pow_finrank_eq_one_of_isGroupLikeElem` and `Hopf.convPow_finrank_eq_one`. Departure: the
formula comes from the Nakayama automorphisms of a left and a right integral, not from the Drinfeld
double. -/
theorem antipode_iterate_four_mul_finrank_proved (k : Type u) (H : Type v) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] :
    (HopfAlgebra.antipode k : H →ₗ[k] H)^[4 * Module.finrank k H] = id ∧
      orderOf (HopfAlgebra.antipode k : Module.End k H) ∣ 4 * Module.finrank k H := by
  have h := Hopf.antipode_iterate_four_mul_finrank k H
  refine ⟨h, orderOf_dvd_of_pow_eq_one (LinearMap.ext fun x => ?_)⟩
  rw [Module.End.pow_apply, h, id_eq, Module.End.one_apply]

end FurtherTheorems
