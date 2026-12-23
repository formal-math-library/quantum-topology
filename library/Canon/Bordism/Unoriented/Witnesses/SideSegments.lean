/-
A bordism between unoriented bordisms with the segments of its two sides run through
reparametrisations.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Lemmas.Bordism.Unoriented.SideSegments

/-!
# Other identifications of the sides

Let `W` be a bordism between bordisms `S` and `T` from `M` to `N`, and let `ℓ` and `κ` be
reparametrisations of the segment `[0, 1]`: maps given by smooth functions with positive
derivative which are the identity near both ends.  Running the collar of the side of `W` over `M`
through `ℓ` and the collar of the side over `N` through `κ`,
`(t, (u, x)) ↦ W.inCollar (t, (ℓ u, x))` and `(t, (u, y)) ↦ W.outCollar (t, (κ u, y))`, gives
another bordism from `S` to `T` on the same manifold, with the same source and target collars:
only the identifications of the two sides with the cylinders over `M` and `N` have changed.  The
corners are respected because `ℓ` and `κ` are the identity near the ends of the segment.

## Main definitions

* `Unoriented.BordismB.TwoBordism.reparamSides W hℓ hκ`: the bordism `W` with the segments of
  its sides run through `ℓ` and `κ`.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-- The bordism `W` with the segments of its two sides run through reparametrisations `ℓ` and
`κ` of the segment `[0, 1]`, maps given by smooth functions with positive derivative which are
the identity near both ends: the new collar of the side over `M` sends `(t, (u, x))` to
`W.inCollar (t, (ℓ u, x))`, the new collar of the side over `N` sends `(t, (u, y))` to
`W.outCollar (t, (κ u, y))`; the manifold and the collars of the source and of the target are
those of `W`. -/
def reparamSides (W : TwoBordism S T) {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : ∃ (L : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ L ∧ (∀ u, 0 < deriv L u) ∧
      (∀ u, u ≤ δ → L u = u) ∧ (∀ u, 1 - δ ≤ u → L u = u) ∧ ∀ u, (ℓ u : ℝ) = L u)
    (hκ : ∃ (K : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ K ∧ (∀ u, 0 < deriv K u) ∧
      (∀ u, u ≤ δ → K u = u) ∧ (∀ u, 1 - δ ≤ u → K u = u) ∧ ∀ u, (κ u : ℝ) = K u) :
    TwoBordism S T where
  carrier := W.carrier
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := fun q => W.inCollar (q.1, cylinderMap M ℓ q.2)
  outCollar := fun q => W.outCollar (q.1, cylinderMap N κ q.2)
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := by
    obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ'⟩ := hℓ
    exact fun q => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier
      (isLocalDiffeomorph_prod_cylinderMap M hL hL' hδ h0 h1 hℓ' q)
      (W.isLocalDiffeomorph_inCollar _)
  injective_inCollar := by
    obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ'⟩ := hℓ
    intro p q h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_inCollar h)
    exact Prod.ext h₁ ((bijective_cylinderMap M hL hL' hδ h0 h1 hℓ').injective h₂)
  isLocalDiffeomorph_outCollar := by
    obtain ⟨K, δ, hδ, hK, hK', h0, h1, hκ'⟩ := hκ
    exact fun q => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier
      (isLocalDiffeomorph_prod_cylinderMap N hK hK' hδ h0 h1 hκ' q)
      (W.isLocalDiffeomorph_outCollar _)
  injective_outCollar := by
    obtain ⟨K, δ, hδ, hK, hK', h0, h1, hκ'⟩ := hκ
    intro p q h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_outCollar h)
    exact Prod.ext h₁ ((bijective_cylinderMap N hK hK' hδ h0 h1 hκ').injective h₂)
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    W.disjoint_range_inCollar_outCollar.mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
  exists_sourceCollar_inCollar := by
    obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ'⟩ := hℓ
    obtain ⟨ε₁, hε₁, h⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨ε₂, hε₂, hfix⟩ := exists_cylinderMap_collar_eq M hL hL' hδ h0 h1 hℓ'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s t x hs ht => ?_⟩
    exact (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _))).trans (congrArg (fun c => W.inCollar (t, c))
        (hfix (s, x) (lt_of_lt_of_le hs (min_le_right _ _))).1.symm)
  exists_sourceCollar_outCollar := by
    obtain ⟨K, δ, hδ, hK, hK', h0, h1, hκ'⟩ := hκ
    obtain ⟨ε₁, hε₁, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨ε₂, hε₂, hfix⟩ := exists_cylinderMap_collar_eq N hK hK' hδ h0 h1 hκ'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s t y hs ht => ?_⟩
    exact (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _))).trans (congrArg (fun c => W.outCollar (t, c))
        (hfix (s, y) (lt_of_lt_of_le hs (min_le_right _ _))).1.symm)
  exists_targetCollar_inCollar := by
    obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ'⟩ := hℓ
    obtain ⟨ε₁, hε₁, h⟩ := W.exists_targetCollar_inCollar
    obtain ⟨ε₂, hε₂, hfix⟩ := exists_cylinderMap_collar_eq M hL hL' hδ h0 h1 hℓ'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s t x hs ht => ?_⟩
    exact (h s t x (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _))).trans (congrArg (fun c => W.inCollar (t, c))
        (hfix (s, x) (lt_of_lt_of_le hs (min_le_right _ _))).2.symm)
  exists_targetCollar_outCollar := by
    obtain ⟨K, δ, hδ, hK, hK', h0, h1, hκ'⟩ := hκ
    obtain ⟨ε₁, hε₁, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨ε₂, hε₂, hfix⟩ := exists_cylinderMap_collar_eq N hK hK' hδ h0 h1 hκ'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s t y hs ht => ?_⟩
    exact (h s t y (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _))).trans (congrArg (fun c => W.outCollar (t, c))
        (hfix (s, y) (lt_of_lt_of_le hs (min_le_right _ _))).2.symm)
  boundary_eq := by
    obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ'⟩ := hℓ
    obtain ⟨K, δ', hδ', hK, hK', h0', h1', hκ'⟩ := hκ
    rw [image_comp_prod_eq W.inCollar (bijective_cylinderMap M hL hL' hδ h0 h1 hℓ').surjective,
      image_comp_prod_eq W.outCollar
        (bijective_cylinderMap N hK hK' hδ' h0' h1' hκ').surjective]
    exact W.boundary_eq

end TwoBordism

end BordismB

end

end Unoriented
