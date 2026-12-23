import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Lemmas.ConfigurationSpace.StrandSplitting

/-!
# The braid group as a fundamental group

The presented braid group is the fundamental group of the configurations of points of the plane.

## Main results

* `Braid.exists_mulEquiv_configBraidGroup`
-/

namespace Braid

/-- The half twist is the half turn of two neighbouring points. -/
theorem halfTwistPoints_eq_halfTurnPoint {n : ℕ} (j : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    halfTwistPoints j t k = ConfigurationSpace.halfTurnPoint j k t := by
  rw [halfTwistPoints, ConfigurationSpace.halfTurnPoint, slot, slot]
  split_ifs <;> ring

/-- An isomorphism of the presented braid group with the fundamental group that sends the
generators to the half twists, with pure braids corresponding to the loops of ordered
configurations. -/
theorem exists_mulEquiv_configBraidGroup (n : ℕ) :
    ∃ Φ : BraidGroup n ≃* ConfigBraidGroup n,
      (∀ j : Fin (n - 1), Φ (BraidGroup.σ j) = halfTwistClass j) ∧
        (ConfigPureBraidGroup.toBraid n).range = (PureBraidGroup n).map Φ.toMonoidHom := by
  obtain ⟨φ, ψ, hφ, hψ, hcomp, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  refine ⟨MulEquiv.ofBijective φ hφ, fun j => hσ j (halfTwistLoop j) fun t =>
    ⟨⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩, rfl,
      fun k => halfTwistPoints_eq_halfTurnPoint j t k⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨b, rfl⟩ := hψ.2 x
    exact ⟨b.1, b.2, (hcomp b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨ψ ⟨b, hb⟩, hcomp ⟨b, hb⟩⟩

end Braid
