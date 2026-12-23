import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The fundamental group of real projective three-space

Real projective three-space is the orbit space of the unit quaternions under the subgroup
`{1, -1}`. Its fundamental group, at the basepoint chosen by `PathConnectedSpace.FundamentalGroup`,
is the group of order two.
-/

/-- A group with two elements is isomorphic to the group of order two. -/
theorem nonempty_mulEquiv_zmod_two_of_card_eq_two {Γ : Type*} [Group Γ] (h : Nat.card Γ = 2) :
    Nonempty (Γ ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : IsCyclic Γ := isCyclic_of_prime_card h
  have e := zmodCyclicMulEquiv hc
  rw [h] at e
  exact ⟨e.symm⟩

namespace Manifold3.SphereQuotient

/-- `π₁(ℝP³) ≅ ℤ/2`, for the fundamental group at the chosen basepoint. -/
theorem nonempty_fundamentalGroup_signSubgroup_mulEquiv :
    Nonempty (PathConnectedSpace.FundamentalGroup (SphereQuotient Quaternion.signSubgroup) ≃*
      Multiplicative (ZMod 2)) :=
  nonempty_mulEquiv_zmod_two_of_card_eq_two
    ((Nat.card_congr MulOpposite.opEquiv.symm).trans (card_fundamentalGroup_signSubgroup _))

end Manifold3.SphereQuotient
