/-
Gauge equivalence and equivalence of normalised states.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory

/-!
# Gauge equivalence of states

States taken without their normalising constant are gauge equivalent exactly when some normalisation
of the second makes them equivalent as normalised states, up to a sign.

## Main result

* `BVBFV.areGaugeEquivalent_iff_areEquivalentUpToSign`
-/

open QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} {gf : GaugeFixing P}
  {c : ResidualBases gf} {gf' : GaugeFixing P} {V : Interaction n P.M ι}
  {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- **Gauge equivalence forgets the normalisation**: two states are gauge equivalent exactly when
the first is equivalent, up to a sign, to the second times a constant with an inverse. -/
theorem areGaugeEquivalent_iff_areEquivalentUpToSign :
    AreGaugeEquivalent c.gaugeData gf'.propagator V P.boundaryOrientation Ψ Ψ' ↔
      ∃ z : StateRingˣ, AreEquivalentUpToSign c gf' V Set.univ Ψ ((z : StateRing) • Ψ') := by
  constructor
  · rintro ⟨u, z, ξ, hu, hz, hξ, hw, hd, h⟩
    exact ⟨hz.unit, 1, u, ξ, .inl rfl, hu, trivial, hξ, hw, hd, by rw [one_smul]; exact h⟩
  · rintro ⟨z, ε, u, ξ, hε, hu, -, hξ, hw, hd, h⟩
    have hε' : IsUnit ε := by
      rcases hε with rfl | rfl
      exacts [isUnit_one, isUnit_one.neg]
    exact ⟨u, ε * z, ξ, hu, hε'.mul z.isUnit, hξ, hw, hd, by rw [mul_smul]; exact h⟩

end BVBFV
