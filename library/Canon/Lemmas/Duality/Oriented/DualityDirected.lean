/-
Poincaré duality on a directed union of open subsets of an oriented manifold.
-/
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Duality.Oriented.CupPairing

/-!
# Duality on a directed union of open sets of an oriented manifold

Let `M` be a Hausdorff manifold with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`) and `S` a non-empty family of open subsets of `M`, directed by
inclusion.  If Poincaré duality in pairing form (`AlgebraicTopology.Oriented.IsPoincareDualityOn`)
holds on every member of `S`, it holds on the union
(`AlgebraicTopology.Oriented.IsPoincareDualityOn.sUnion`).  This is the limit step of the
induction over the open subsets of `M`; the statements on cochains which do not involve the
orientation are those of `Canon.Lemmas.Duality.DualityDirected`.
-/

open CategoryTheory Opposite Set

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **Poincaré duality passes to directed unions.**  Let `M` be a Hausdorff oriented manifold
and `S` a non-empty family of open subsets of `M`, directed by inclusion.  If Poincaré duality
in pairing form holds on every member of `S`, it holds on the union of `S`. -/
theorem IsPoincareDualityOn.sUnion (hO : IsOrientation O) {S : Set (Set M)}
    (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ W ∈ S, IsOpen W)
    (h : ∀ W ∈ S, IsPoincareDualityOn O W) : IsPoincareDualityOn O (⋃₀ S) := by
  have hsub : ∀ W ∈ S, W ⊆ ⋃₀ S := fun W hW => subset_sUnion_of_mem hW
  have hU : IsOpen (⋃₀ S) := isOpen_sUnion hopen
  refine ⟨?_, ?_, ?_⟩
  · -- the cup pairing detects the coboundaries
    intro j ψ hψ hpair
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hbz => ?_
    obtain ⟨W, hWS, hzW⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hz
    have hψW : ψ ∈ coboundariesOn W j :=
      (h W hWS).mem_coboundariesOn (cocyclesOn_anti (hsub W hWS) j hψ) fun q hjq φ hφ => by
        rw [cupPairing_eq_of_subset hO hjq (hopen W hWS) hU (hsub W hWS) hψ hφ]
        exact hpair q hjq φ (compactSupportCocycles_mono (hsub W hWS) q hφ)
    exact linearCombination_eq_zero_of_mem_coboundariesOn hψW hzW hbz
  · -- every functional is a cup pairing
    intro j q hjq l hl
    -- a solution on every member of the family
    have hex : ∀ W ∈ S, ∃ ψ ∈ cocyclesOn W j,
        ∀ φ ∈ compactSupportCocycles W q, cupPairing O W ψ φ = l φ := fun W hWS =>
      (h W hWS).exists_cupPairing_eq hjq l
        ((compactSupportCoboundaries_mono (hsub W hWS) q).trans hl)
    choose! Ψ hΨc hΨ using hex
    -- two solutions differ by a coboundary on the smaller set
    have hcompat : ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ⊆ W₂ → Ψ W₁ - Ψ W₂ ∈ coboundariesOn W₁ j := by
      intro W₁ h₁ W₂ h₂ h₁₂
      have hc₂ : Ψ W₂ ∈ cocyclesOn W₁ j := cocyclesOn_anti h₁₂ j (hΨc W₂ h₂)
      refine (h W₁ h₁).mem_coboundariesOn (Submodule.sub_mem _ (hΨc W₁ h₁) hc₂) ?_
      intro q' hjq' φ hφ
      obtain rfl : q = q' := by omega
      rw [cupPairing_sub_left hO (hopen W₁ h₁) hjq (hΨc W₁ h₁) hc₂ hφ, hΨ W₁ h₁ φ hφ,
        cupPairing_eq_of_subset hO hjq (hopen W₁ h₁) (hopen W₂ h₂) h₁₂ (hΨc W₂ h₂) hφ,
        hΨ W₂ h₂ φ (compactSupportCocycles_mono h₁₂ q hφ), sub_self]
    -- hence they take the same values on the cycles carried by the smaller set, and glue
    obtain ⟨ψ, hψW⟩ := exists_cochain_forall_linearCombination_eq_of_directedOn hne hdir hopen Ψ
      fun W₁ h₁ W₂ h₂ h₁₂ z hz hbz => by
        have e := linearCombination_eq_zero_of_mem_coboundariesOn (hcompat W₁ h₁ W₂ h₂ h₁₂) hz hbz
        rwa [linearCombination_sub_cochain, sub_eq_zero] at e
    have hψΨ : ∀ W ∈ S, ψ - Ψ W ∈ coboundariesOn W j := fun W hW =>
      mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hzW hbz => by
        rw [linearCombination_sub_cochain, hψW W hW z hzW hbz, sub_self]
    have hψ : ψ ∈ cocyclesOn (⋃₀ S) j := by
      refine mem_cocyclesOn.2 fun σ hσ => ?_
      obtain ⟨W, hWS, hσW⟩ := exists_subset_of_isCompact_of_directedOn
        (isCompact_range (SingularSimplex.toMap σ).continuous) hne hdir hopen
        (range_subset_iff.mpr hσ)
      rw [singularCoboundary_apply_eq_of_forall_linearCombination_eq (hψW W hWS) σ
        fun t => hσW (mem_range_self t)]
      exact mem_cocyclesOn.1 (hΨc W hWS) σ fun t => hσW (mem_range_self t)
    refine ⟨ψ, hψ, fun φ hφ => ?_⟩
    obtain ⟨W, hWS, hφW⟩ := (mem_compactSupportCocycles_sUnion hne hdir hopen).1 hφ
    have hψW' : ψ ∈ cocyclesOn W j := cocyclesOn_anti (hsub W hWS) j hψ
    have e := cupPairing_sub_left hO (hopen W hWS) hjq hψW' (hΨc W hWS) hφW
    rw [cupPairing_eq_zero_of_mem_coboundariesOn hO (hopen W hWS) hjq (hψΨ W hWS) hφW,
      hΨ W hWS φ hφW, eq_comm, sub_eq_zero] at e
    rw [← cupPairing_eq_of_subset hO hjq (hopen W hWS) hU (hsub W hWS) hψ hφW, e]
  · -- vanishing above the dimension
    intro q hq φ hφ
    obtain ⟨W, hWS, hφW⟩ := (mem_compactSupportCocycles_sUnion hne hdir hopen).1 hφ
    exact compactSupportCoboundaries_mono (hsub W hWS) q
      ((h W hWS).compactSupportCocycles_le q hq hφW)

end Oriented

end AlgebraicTopology
