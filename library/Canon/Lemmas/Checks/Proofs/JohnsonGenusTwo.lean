/-
The Johnson homomorphism is onto in every positive genus.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs

/-!
# The Johnson homomorphism in genus two

The Johnson homomorphism of the Torelli group of a compact surface with one boundary circle exists,
is unique and maps onto the third exterior power of the first homology, in every genus `g ≥ 1`, in
particular in genus two.  `Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved` states
this from genus three on.

## Main results

* `Checks.JohnsonGenusTwo.existsUnique_isJohnsonHomomorphism_and_surjective`
-/

open scoped Manifold ContDiff

namespace Checks.JohnsonGenusTwo

open Surface

open private existsUnique_and_surjective_of_basis from Canon.Surface.JohnsonHomomorphism.Proofs

/-- **The Johnson homomorphism in positive genus.** On a compact surface of genus `g ≥ 1` with one
boundary circle there is exactly one Johnson homomorphism, and it is onto. -/
theorem existsUnique_isJohnsonHomomorphism_and_surjective {S : Type} [TopologicalSpace S]
    [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hS : IsOfType S g 1 0) (hg : 1 ≤ g) (x₀ : S)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ → Function.Surjective τ := by
  have := hS.pathConnectedSpace
  obtain ⟨E, b, hb, hbi, hrange, hE, hreal⟩ := exists_boundaryWordBasis o hg hS hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o b hbi hrange hb E hE
  exact existsUnique_and_surjective_of_basis o hx₀ E
    ((FundamentalGroup.circleLoop b).cast hb.symm hb.symm)
    (fun t => by rw [← hrange]; exact ⟨_, rfl⟩) hE hreal Q hQ huniq hk hQv

end Checks.JohnsonGenusTwo
