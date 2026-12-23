/-
The nilpotency of `t - 1` near a compact set, on rational cochains.
-/
import Canon.Lemmas.CyclicCover.GermChains
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Duality.DirectedUnion

/-!
# Nilpotency of `t - 1` near a compact set, on rational cochains

Let `p : E → Y` be a quotient covering map by the integers, `j : Y → M` a map and `K` a set of
`M` near which `t - 1` is nilpotent of order `a` on homology
(`CyclicCovering.IsShiftNilpotentNear`).  Write `τ` for the pull-back of rational cochains of
`E` along the deck transformation `y ↦ 1 +ᵥ y`.  Then every open neighbourhood `N` of `K`
contains an open neighbourhood `N'` of `K` such that, for every rational cochain `β` of `E`
whose coboundary vanishes on the part of `E` over `N`, the cochain `(τ - 1) ^ a β` agrees with
a coboundary on the part of `E` over `N'`
(`CyclicCovering.IsShiftNilpotentNear.exists_isVanishingOn`).

In terms of the cochains that vanish on the part of `E` over some neighbourhood of `K` (the
cochains with support away from `K`): `(τ - 1) ^ a` kills the kernel and the cokernel of the
map from their cohomology to the cohomology of `E`.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The value of the pull-back of a cochain along a continuous map on a chain is the value of
the cochain on the push-forward of the chain. -/
theorem linearCombination_singularCochainMap {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] (k : ℕ) (f : C(X, X')) (β : singularCochain X' ℚ k)
    (z : singularChain X k) :
    Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ k f β) z =
      Finsupp.linearCombination ℤ β (singularChainPush k f z) :=
  (linearCombination_singularChainPush k f β z).symm

/-- The value of `(τ - 1) ^ a β` on a chain `z` is the value of `β` on `(t - 1) ^ a z`, where
`τ` is the pull-back of cochains and `t` the push-forward of chains along the deck
transformation. -/
theorem linearCombination_pow_sub_one (hp : IsAddQuotientCoveringMap p ℤ) (k a : ℕ)
    (β : singularCochain E ℚ k) (z : singularChain E k) :
    Finsupp.linearCombination ℤ (((singularCochainMap ℚ ℚ k (deck hp 1) - 1) ^ a) β) z =
      Finsupp.linearCombination ℤ β (((singularChainPush k (deck hp 1) - 1) ^ a) z) := by
  induction a generalizing β with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply, map_sub,
      ← linearCombination_singularCochainMap]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib]

/-- **Nilpotency of `t - 1` near a set, on rational cochains.**  If `t - 1` is nilpotent of
order `a` near `K`, then every open neighbourhood `N` of `K` contains an open neighbourhood `N'`
of `K` with the following property.  Let `β` be a rational cochain of the covering space whose
coboundary vanishes on the part over `N`, and let `τ` be the pull-back of cochains along the
deck transformation `y ↦ 1 +ᵥ y`.  If `β` has degree `0`, then `(τ - 1) ^ a β` vanishes on the
part over `N'`; if `β` has positive degree, then `(τ - 1) ^ a β` differs from a coboundary by a
cochain that vanishes on the part over `N'`. -/
theorem IsShiftNilpotentNear.exists_isVanishingOn {M : Type*} [TopologicalSpace M]
    {hp : IsAddQuotientCoveringMap p ℤ} {j : Y → M} {K : Set M} {a : ℕ}
    (h : IsShiftNilpotentNear hp j K a) {N : Set M} (hN : IsOpen N) (hKN : K ⊆ N) :
    ∃ N' : Set M, IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧
      (∀ β : singularCochain E ℚ 0,
        IsVanishingOn (singularCoboundary ℚ E ℚ 0 β) (p ⁻¹' (j ⁻¹' N)) →
        IsVanishingOn (((singularCochainMap ℚ ℚ 0 (deck hp 1) - 1) ^ a) β)
          (p ⁻¹' (j ⁻¹' N'))) ∧
      ∀ (k : ℕ) (β : singularCochain E ℚ (k + 1)),
        IsVanishingOn (singularCoboundary ℚ E ℚ (k + 1) β) (p ⁻¹' (j ⁻¹' N)) →
        ∃ γ : singularCochain E ℚ k,
          IsVanishingOn (((singularCochainMap ℚ ℚ (k + 1) (deck hp 1) - 1) ^ a) β -
            singularCoboundary ℚ E ℚ k γ) (p ⁻¹' (j ⁻¹' N')) := by
  obtain ⟨N', hN', hKN', hsub, hchain⟩ := h.exists_singularChainBoundary_eq hN hKN
  -- the cochain `(τ - 1) ^ a β` vanishes on the cycles carried by the part over `N'`
  have key : ∀ (k : ℕ) (β : singularCochain E ℚ k),
      IsVanishingOn (singularCoboundary ℚ E ℚ k β) (p ⁻¹' (j ⁻¹' N)) →
      ∀ z ∈ singularChainsIn E (p ⁻¹' (j ⁻¹' N')) k, singularChainBoundary E k z = 0 →
        Finsupp.linearCombination ℤ
          (((singularCochainMap ℚ ℚ k (deck hp 1) - 1) ^ a) β) z = 0 := by
    intro k β hβ z hz hdz
    obtain ⟨w, hw, hwz⟩ := hchain k z hz hdz
    rw [linearCombination_pow_sub_one, ← hwz, ← linearCombination_singularCoboundary_eq (R := ℚ)]
    exact hβ.linearCombination_eq_zero hw
  refine ⟨N', hN', hKN', hsub, fun β hβ σ hσ => ?_, fun k β hβ => ?_⟩
  · have h0 := key 0 β hβ (Finsupp.single σ 1)
      (single_mem_singularChainsIn_of_forall_mem σ hσ 1) rfl
    rwa [Finsupp.linearCombination_single, one_smul] at h0
  · obtain ⟨γ, hγ⟩ := exists_cochain_eq_coboundary_on
      (((singularCochainMap ℚ ℚ (k + 1) (deck hp 1) - 1) ^ a) β) (key (k + 1) β hβ)
    exact ⟨γ, fun σ hσ => by rw [Pi.sub_apply, hγ σ hσ, sub_self]⟩

end CyclicCovering
