/-
The fundamental group of the ordered configurations of points in the plane as the pure braid group.
-/
import Canon.Lemmas.Braid.ConfigBraidGroup

/-!
# Loops of ordered configurations are pure braids

The fundamental group of the ordered configurations of `n` points in the plane is isomorphic to the
kernel of the homomorphism from Artin's braid group to the permutations of the strands.

## Main results

* `Braid.exists_mulEquiv_configPureBraidGroup`: the isomorphism, compatible with the one for
  unordered configurations.
-/

namespace Braid

/-- **Loops of ordered configurations are pure braids.**  There are isomorphisms of the presented
braid group with the fundamental group of the unordered configurations, which sends the generators
to the half twists, and of its subgroup of pure braids with the fundamental group of the ordered
configurations.  Forgetting the order of the points is the inclusion of the pure braids. -/
theorem exists_mulEquiv_configPureBraidGroup (n : ℕ) :
    ∃ (Φ : BraidGroup n ≃* ConfigBraidGroup n) (Ψ : PureBraidGroup n ≃* ConfigPureBraidGroup n),
      (∀ j : Fin (n - 1), Φ (BraidGroup.σ j) = halfTwistClass j) ∧
        ∀ b : PureBraidGroup n, ConfigPureBraidGroup.toBraid n (Ψ b) = Φ b := by
  obtain ⟨φ, ψ, hφ, hψ, hcomp, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  exact ⟨MulEquiv.ofBijective φ hφ, MulEquiv.ofBijective ψ hψ, fun j => hσ j (halfTwistLoop j)
    fun t => ⟨⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩, rfl,
      halfTwistPoints_eq_halfTurnPoint j t⟩, hcomp⟩

end Braid
