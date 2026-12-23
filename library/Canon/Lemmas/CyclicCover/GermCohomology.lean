/-
The cohomology with supports away from a compact set, compared with the cohomology of an
infinite cyclic covering: a power of `t - 1` kills the kernel and the cokernel.
-/
import Canon.Lemmas.CyclicCover.GermCochains
import Canon.Lemmas.Duality.MilnorShift.Sequence

/-!
# Cohomology with supports away from a compact set

Let `p : E → Y` be a quotient covering map by the integers, `j : Y → M` a map and `K` a set of
`M` near which `t - 1` is nilpotent of order `a` on homology.  Let `C` be the family of the
rational cochains of `E` that vanish on the part of `E` over some open neighbourhood of `K`: the
cochains with support away from `K`.  Write `τ` for the pull-back of cochains along the deck
transformation.  On representatives, `(τ - 1) ^ a` kills the kernel and the cokernel of the map
from the cohomology of `C` to the cohomology of `E`:

* `CyclicCovering.IsShiftNilpotentNear.exists_mem_sub_mem_singularCoboundaries`: for a cocycle
  `ψ` of `E`, the cocycle `(τ - 1) ^ a ψ` is cohomologous to a cocycle in `C`;
* `CyclicCovering.IsShiftNilpotentNear.pow_sub_one_mem_coboundariesOf`: for a cochain `φ` in `C`
  that is a coboundary in `E`, the cochain `(τ - 1) ^ a φ` is the coboundary of a cochain in
  `C`.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The powers of `τ - 1` commute with the coboundary, where `τ` is the pull-back of cochains
along the deck transformation. -/
theorem singularCoboundary_pow_sub_one (hp : IsAddQuotientCoveringMap p ℤ) (k a : ℕ)
    (β : singularCochain E ℚ k) :
    singularCoboundary ℚ E ℚ k (((singularCochainMap ℚ ℚ k (deck hp 1) - 1) ^ a) β) =
      ((singularCochainMap ℚ ℚ (k + 1) (deck hp 1) - 1) ^ a) (singularCoboundary ℚ E ℚ k β) := by
  induction a generalizing β with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, LinearMap.sub_apply,
      LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply, map_sub,
      singularCochainMap_singularCoboundary]

variable {M : Type*} [TopologicalSpace M] {hp : IsAddQuotientCoveringMap p ℤ} {j : Y → M}
  {K : Set M} {a : ℕ} {C : ∀ k, Submodule ℚ (singularCochain E ℚ k)}

/-- **A power of `t - 1` kills the cokernel of the map from the cohomology with supports away
from `K`.**  Let `t - 1` be nilpotent of order `a` near `K`, and let `C` be the family of the
cochains that vanish on the part of `E` over some open neighbourhood of `K`.  For every rational
cocycle `ψ` of `E` there is a cocycle `ψ'` in `C` such that `(τ - 1) ^ a ψ - ψ'` is a
coboundary. -/
theorem IsShiftNilpotentNear.exists_mem_sub_mem_singularCoboundaries
    (h : IsShiftNilpotentNear hp j K a)
    (hC : ∀ (k : ℕ) (φ : singularCochain E ℚ k), φ ∈ C k ↔
      ∃ N : Set M, IsOpen N ∧ K ⊆ N ∧ IsVanishingOn φ (p ⁻¹' (j ⁻¹' N)))
    (q : ℕ) {ψ : singularCochain E ℚ q} (hψ : singularCoboundary ℚ E ℚ q ψ = 0) :
    ∃ ψ' ∈ C q, singularCoboundary ℚ E ℚ q ψ' = 0 ∧
      ((singularCochainMap ℚ ℚ q (deck hp 1) - 1) ^ a) ψ - ψ' ∈
        singularCoboundariesB ℚ E ℚ q := by
  obtain ⟨N', hN', hKN', -, h0, hs⟩ := h.exists_isVanishingOn isOpen_univ (Set.subset_univ K)
  have hδ : singularCoboundary ℚ E ℚ q
      (((singularCochainMap ℚ ℚ q (deck hp 1) - 1) ^ a) ψ) = 0 := by
    rw [singularCoboundary_pow_sub_one, hψ, map_zero]
  have hvan : IsVanishingOn (singularCoboundary ℚ E ℚ q ψ) (p ⁻¹' (j ⁻¹' Set.univ)) := by
    rw [hψ]
    exact isVanishingOn_zero _ _
  cases q with
  | zero =>
    exact ⟨_, (hC 0 _).2 ⟨N', hN', hKN', h0 ψ hvan⟩, hδ, by
      rw [sub_self]
      exact Submodule.zero_mem _⟩
  | succ l =>
    obtain ⟨ξ, hξ⟩ := hs l ψ hvan
    refine ⟨_, (hC (l + 1) _).2 ⟨N', hN', hKN', hξ⟩, ?_, ?_⟩
    · rw [map_sub, hδ, singularCoboundary_singularCoboundary, sub_zero]
    · rw [sub_sub_cancel]
      exact mem_singularCoboundaries_succ.2 ⟨ξ, rfl⟩

/-- **A power of `t - 1` kills the kernel of the map from the cohomology with supports away
from `K`.**  Let `t - 1` be nilpotent of order `a` near `K`, and let `C` be the family of the
cochains that vanish on the part of `E` over some open neighbourhood of `K`.  If a cochain `φ`
in `C` is a coboundary in `E`, then `(τ - 1) ^ a φ` is the coboundary of a cochain in `C`. -/
theorem IsShiftNilpotentNear.pow_sub_one_mem_coboundariesOf
    (h : IsShiftNilpotentNear hp j K a)
    (hC : ∀ (k : ℕ) (φ : singularCochain E ℚ k), φ ∈ C k ↔
      ∃ N : Set M, IsOpen N ∧ K ⊆ N ∧ IsVanishingOn φ (p ⁻¹' (j ⁻¹' N)))
    (q : ℕ) {φ : singularCochain E ℚ q} (hφ : φ ∈ C q)
    (hφ' : φ ∈ singularCoboundariesB ℚ E ℚ q) :
    ((singularCochainMap ℚ ℚ q (deck hp 1) - 1) ^ a) φ ∈ MilnorShift.coboundariesOf C q := by
  cases q with
  | zero =>
    rw [mem_singularCoboundaries_zero.1 hφ', map_zero]
    exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨β, rfl⟩ := mem_singularCoboundaries_succ.1 hφ'
    obtain ⟨N, hN, hKN, hvan⟩ := (hC (l + 1) _).1 hφ
    obtain ⟨N', hN', hKN', -, h0, hs⟩ := h.exists_isVanishingOn hN hKN
    rw [MilnorShift.mem_coboundariesOf_succ]
    cases l with
    | zero =>
      exact ⟨_, (hC 0 _).2 ⟨N', hN', hKN', h0 β hvan⟩, singularCoboundary_pow_sub_one hp 0 a β⟩
    | succ l =>
      obtain ⟨ξ, hξ⟩ := hs l β hvan
      refine ⟨_, (hC (l + 1) _).2 ⟨N', hN', hKN', hξ⟩, ?_⟩
      rw [map_sub, singularCoboundary_singularCoboundary, sub_zero,
        singularCoboundary_pow_sub_one]

end CyclicCovering
