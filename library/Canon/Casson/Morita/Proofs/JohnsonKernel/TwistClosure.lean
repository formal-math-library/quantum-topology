/-
The twists of the handles and of the joins generate a quotient that kills the block twists.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGeneration
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Identities

/-!
# Generation by the twists of the chain

The exchange of two neighbouring handles is a product of the twists of the two handles and of
their join.  So in a quotient where the twists of blocks vanish, the images of these twists
generate.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exchange_mem_of_twists`: the exchange;
* `FiniteTypeFoundations.JohnsonKernel.closure_twists_eq_top`: the generation.
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

/-- The five twists of the chain of two handles, with the signs in which neighbours braid. -/
def chainFactors : List (wordStabilizer 2) :=
  [alpha 0, (beta 0)⁻¹, (gamma (0 : Fin 1))⁻¹, (beta 1)⁻¹, alpha 1]

/-- The twists of the handles that follow the inverse cube of the chain in the exchange. -/
def exchangeFactors : List (wordStabilizer 2) :=
  [alpha 0, alpha 0, alpha 0, (beta 0)⁻¹, alpha 0, alpha 0, (beta 0)⁻¹, (beta 0)⁻¹, alpha 0,
    alpha 1, (beta 1)⁻¹, alpha 1]

/-- **The exchange of two handles as a product of the twists of the chain.** -/
theorem exchange_eq_prod :
    exchange (0 : Fin 1) =
      (invFactors (chainFactors ++ chainFactors ++ chainFactors) ++ exchangeFactors).prod := by
  rw [← List.prod_singleton (x := exchange (0 : Fin 1))]
  exact prod_eq_prod (by decide +kernel)

/-- An exchange lies in every subgroup with the twists of the handles and of the joins. -/
theorem exchange_mem_of_twists {n : ℕ} (K : Subgroup (wordStabilizer (n + 1)))
    (hA : ∀ i, alpha i ∈ K ∧ beta i ∈ K) (hG : ∀ k : Fin n, gamma k ∈ K) (k : Fin n) :
    exchange k ∈ K := by
  have h : (k : ℕ) + 2 ≤ n + 1 := by omega
  suffices exchange (0 : Fin 1) ∈ K.comap (window h) by
    rwa [Subgroup.mem_comap, window_exchange] at this
  have hab : ∀ i : Fin 2, alpha i ∈ K.comap (window h) ∧ beta i ∈ K.comap (window h) := fun i => by
    simp only [Subgroup.mem_comap, (window_alpha_beta h i).1, (window_alpha_beta h i).2]
    exact hA _
  have hg : gamma (0 : Fin 1) ∈ K.comap (window h) := by
    rw [Subgroup.mem_comap, window_gamma]
    exact hG _
  have hc : ∀ x ∈ chainFactors, x ∈ K.comap (window h) := by
    simp only [chainFactors, List.forall_mem_cons, inv_mem_iff]
    exact ⟨(hab 0).1, (hab 0).2, hg, (hab 1).2, (hab 1).1, List.forall_mem_nil _⟩
  have he : ∀ x ∈ exchangeFactors, x ∈ K.comap (window h) := by
    simp only [exchangeFactors, List.forall_mem_cons, inv_mem_iff]
    exact ⟨(hab 0).1, (hab 0).1, (hab 0).1, (hab 0).2, (hab 0).1, (hab 0).1, (hab 0).2, (hab 0).2,
      (hab 0).1, (hab 1).1, (hab 1).2, (hab 1).1, List.forall_mem_nil _⟩
  rw [exchange_eq_prod]
  refine list_prod_mem fun x hx => ?_
  simp only [invFactors, List.mem_append, List.mem_reverse, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact inv_mem (hc y (by tauto))
  · exact he x hx

/-- **The images of the twists of the handles and of the joins generate** a group onto which the
stabiliser maps with the twists of blocks killed. -/
theorem closure_twists_eq_top {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)
    (hsurj : Function.Surjective π) (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) :
    Subgroup.closure ({x | ∃ i, x = π (alpha i) ∨ x = π (beta i)} ∪
      {x | ∃ k : Fin (n + 1), x = π (gamma k)}) = ⊤ := by
  set T := Subgroup.closure ({x | ∃ i, x = π (alpha i) ∨ x = π (beta i)} ∪
    {x | ∃ k : Fin (n + 1), x = π (gamma k)})
  have hA : ∀ i, alpha i ∈ T.comap π ∧ beta i ∈ T.comap π := fun i =>
    ⟨Subgroup.subset_closure (Or.inl ⟨i, Or.inl rfl⟩),
      Subgroup.subset_closure (Or.inl ⟨i, Or.inr rfl⟩)⟩
  have hG : ∀ k : Fin (n + 1), gamma k ∈ T.comap π := fun k =>
    Subgroup.subset_closure (Or.inr ⟨k, rfl⟩)
  have htop := eq_top_of_twists (T.comap π) hA
    (fun k => ⟨hG k, exchange_mem_of_twists _ hA hG k⟩)
    fun p h hp => Subgroup.mem_comap.2 (hπ p h hp ▸ one_mem T)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨θ, rfl⟩ := hsurj x
  exact (htop ▸ Subgroup.mem_top θ : θ ∈ T.comap π)

end FiniteTypeFoundations.JohnsonKernel
