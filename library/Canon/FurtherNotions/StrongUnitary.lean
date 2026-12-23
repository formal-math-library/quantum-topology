/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily

/-!
# The unitary operators with the strong topology

## Main definitions

* `Supplements.StrongUnitary H`: the unitary operators of `H` with the strong topology.
* `Supplements.StrongUnitary.scalarLoop H`: the loop of the scalar operators.
-/

noncomputable section

open KTheory

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The unitary operators of a Hilbert space, with the strong topology: that of the convergence at
each vector. -/
def StrongUnitary : Type :=
  unitary (H →L[ℂ] H)

namespace StrongUnitary

/-- A unitary operator as a point of the space. -/
def mk (u : unitary (H →L[ℂ] H)) : StrongUnitary H :=
  u

/-- The unitary operator of a point of the space. -/
def out (u : StrongUnitary H) : unitary (H →L[ℂ] H) :=
  u

instance : TopologicalSpace (StrongUnitary H) :=
  .induced (fun u (x : H) => (u.out : H →L[ℂ] H) x) Pi.topologicalSpace

/-- A map to the unitary operators is continuous when it is continuous at each vector. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → StrongUnitary H} :
    Continuous f ↔ ∀ x : H, Continuous fun y => ((f y).out : H →L[ℂ] H) x :=
  continuous_induced_rng.trans continuous_pi_iff

variable (H) in
/-- The loop `t ↦ exp (2 π i t)` of scalar operators. -/
def scalarLoop : Path (mk (1 : unitary (H →L[ℂ] H))) (mk 1) where
  toFun t := mk (phase ((t : ℝ) : UnitAddCircle))
  continuous_toFun := continuous_iff.2 fun x => by
    change Continuous fun t : unitInterval => (AddCircle.toCircle ((t : ℝ) : UnitAddCircle) : ℂ) • x
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((AddCircle.continuous_mk' 1).comp continuous_subtype_val))).smul continuous_const
  source' := by simp
  target' := by
    change mk (phase ((1 : ℝ) : UnitAddCircle)) = mk 1
    rw [AddCircle.coe_period, phase_zero]

end StrongUnitary

end Supplements
