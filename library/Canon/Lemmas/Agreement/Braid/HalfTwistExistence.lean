import Canon.Braid.Basic
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup

/-!
# An isomorphism that sends the generators to half twists

Artin's isomorphism of the presented braid group with the fundamental group of the configurations,
as a lemma for examples.

## Main results

* `RefAgreement.Braid.exists_mulEquiv_halfTwistClass`: such an isomorphism exists.
-/

namespace RefAgreement.Braid

/-- Some isomorphism of the presented braid group with the configuration braid group sends each
generator to the class of its half twist. -/
theorem exists_mulEquiv_halfTwistClass (n : ℕ) :
    ∃ Φ : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n,
      ∀ j : Fin (n - 1), Φ (_root_.Braid.BraidGroup.σ j) = _root_.Braid.halfTwistClass j := by
  obtain ⟨φ, _, hφ, -, -, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  refine ⟨MulEquiv.ofBijective φ hφ, fun j => hσ j (_root_.Braid.halfTwistLoop j) fun t =>
    ⟨⟨_root_.Braid.halfTwistPoints j t, _root_.Braid.halfTwistPoints_injective j t⟩, rfl,
      fun k => ?_⟩⟩
  show _root_.Braid.halfTwistPoints j t k = ConfigurationSpace.halfTurnPoint j k t
  rw [_root_.Braid.halfTwistPoints, ConfigurationSpace.halfTurnPoint, _root_.Braid.slot,
    _root_.Braid.slot]
  split_ifs <;> ring

end RefAgreement.Braid
