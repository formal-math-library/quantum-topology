import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# The universal cameral cover in rank one

The Weyl group of a group of rank one acts on its Cartan algebra `𝔱 = Spec ℚ[x]` by signs. The map
`𝔱 → 𝔱 // W` is the universal cameral cover; it is ramified at the origin.

## Main definitions

* `ComplementaryLemmas.RegularCentralizer.signAction`: the action of `±1` on `ℚ[x]`
* `ComplementaryLemmas.RegularCentralizer.lineAction`: the action of the Weyl group on `ℚ[x]`
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.RegularCentralizer

/-- The action of `±1` on `ℚ[x]` by `x ↦ ±x`. -/
def signAction : ℤˣ →* RingAut ℚ[X] where
  toFun u := if u = 1 then 1 else (algEquivAevalNegX (R := ℚ)).toRingEquiv
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (algEquivAevalNegX (R := ℚ)).toRingEquiv *
        (algEquivAevalNegX (R := ℚ)).toRingEquiv = 1 :=
      RingEquiv.ext fun p => (algEquivAevalNegX (R := ℚ)).left_inv p
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h]

/-- `±1` fixes the constants of `ℚ[x]`. -/
theorem signAction_C (u : ℤˣ) (c : ℚ) : signAction u (C c) = C c := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one]
    rfl
  · exact (algEquivAevalNegX (R := ℚ)).commutes c

/-- `±1` fixes the origin of the line. -/
theorem eval_zero_signAction (u : ℤˣ) (p : ℚ[X]) : (signAction u p).eval 0 = p.eval 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one]
    rfl
  · show (aeval (-X) p).eval 0 = p.eval 0
    rw [← comp_eq_aeval, eval_comp, eval_neg, eval_X, neg_zero]

/-- The action of the Weyl group of a group of rank one on its Cartan algebra `𝔱 = Spec ℚ[x]`. -/
def lineAction {ι : Type*} (P : RootDatum ι ℤ ℤ) : P.weylGroup →* RingAut ℚ[X] :=
  signAction.comp ((LinearEquiv.det.comp (RootPairing.Equiv.weightHom P)).comp
    P.weylGroup.subtype)

end ComplementaryLemmas.RegularCentralizer
