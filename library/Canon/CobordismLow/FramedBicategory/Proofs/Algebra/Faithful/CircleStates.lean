import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CircleImages

/-!
# Closed states as circles

Before closing, the circle of degree `q` of the powers which slide off the evaluation is the state
of `q - 1` turns. So the state of `n` turns, closed by the evaluation, is the circle of degree
`n + 1`.

## Main results

* `CobordismLow.FullyDualData.nonempty_evLeft_comp_pow_iso_state`: the circles before closing.
* `CobordismLow.FullyDualData.nonempty_state_comp_ev_iso_circle`: the closed states.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FullyDualData

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)

/-- The left adjoint followed by a power on the object alone is the state of one turn less. -/
theorem nonempty_evLeft_comp_pow_iso_state (q : ℤ) :
    Nonempty (D.evLeft ≫ D.circlePowers.pow (q, 0) ≅ D.state (q - 1)) := by
  obtain ⟨l⟩ := D.nonempty_evLeft_iso_state
  obtain ⟨s⟩ := D.nonempty_circlePowers_pow_iso q
  obtain ⟨m⟩ := D.nonempty_state_shift (-1) q
  exact ⟨whiskerRightIso l _ ≪≫ whiskerLeftIso _ s ≪≫ m ≪≫
    eqToIso (congrArg D.state (neg_add_eq_sub 1 q))⟩

/-- A closed state is the circle of the next degree. -/
theorem nonempty_state_comp_ev_iso_circle (n : ℤ) :
    Nonempty (D.state n ≫ D.ev ≅ D.circlePowers.circle D.adjLeft (n + 1)) := by
  obtain ⟨c⟩ := D.nonempty_circle_iso_state_comp_ev (D.nonempty_circlePowers_pow_iso (n + 1))
  exact ⟨eqToIso (congrArg (D.state · ≫ D.ev) (add_sub_cancel_right n 1).symm) ≪≫ c.symm⟩

end CobordismLow.FullyDualData
