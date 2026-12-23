/-
A quotient that kills the Torelli part of the group fixing `a 0` kills the whole Torelli part.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeLifts
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeSystem

/-!
# The Torelli part of a quotient of the stabiliser

A homomorphism of the stabiliser of the surface word that kills the twists of blocks, the
automorphisms inner modulo the word and the elements of the group fixing `a 0` acting trivially
on the classes, and loses nothing of the action, kills everything acting trivially on the
classes: its edge lifts make the cosets cover the graph of primitive classes.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_eq_one_of_fixing`
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

/-- **The kernel of the action is killed** as soon as its part in the group fixing `a 0` is. -/
theorem map_eq_one_of_fixing {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)
    (hsurj : Function.Surjective π) (hker : π.ker ≤ (homologyHom (n + 2)).ker)
    (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) (hinner : ∀ θ w, Realises θ w → π θ = 1)
    (hfix : ∀ θ ∈ fixingGroup n, homologyHom (n + 2) θ = 1 → π θ = 1)
    {θ : wordStabilizer (n + 2)} (hθ : homologyHom (n + 2) θ = 1) : π θ = 1 := by
  obtain ⟨q, hq, r, hr, e⟩ := exists_degenerate_lift π hπ hinner
  have hr' : π r ∈ baseStabiliser π := by
    have h := Subgroup.mem_map_of_mem π hr
    rwa [Subgroup.map_sup, MonoidHom.map_zpowers] at h
  exact IsEdgeQuotient.map_eq_one
    { surjective := hsurj
      ker_le := hker
      block := hπ
      fixing := hfix
      flip_conj := flip_conj_mem π hπ hinner
      edge := edge_conj_gamma_mem π hπ hinner
      triangle := ⟨π q, (IsEdgeQuotient.mem_baseStabiliser hq).1, π r, hr', by
        rw [e]; simp only [map_mul, mul_assoc]⟩ } hθ

end FiniteTypeFoundations.JohnsonKernel

end
