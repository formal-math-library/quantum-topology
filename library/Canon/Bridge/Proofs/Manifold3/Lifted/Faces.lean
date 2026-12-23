/-
Lifted faces that cross a lifted cut surface at most once.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Halves

/-!
# Lifted faces that cross at most once

When what a lifted face has over the cut set is connected it meets the lifted piece of at most
one edge, in a connected set, and so it leaves one half in each region that it meets.  This holds
for a face over which the cover has a section whose crossing with the cut set is connected: a disc
crossed in one arc.

## Main results

* `Canon.TwoSidedCut.subsingleton_crossed`: at most one edge.
* `Canon.TwoSidedCut.isPreconnected_inter_pieceSet`: crossed in a connected set.
* `Canon.TwoSidedCut.isPreconnected_image_inter_preimage`: the case of a section.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter

namespace Canon.TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

/-- A connected set over the cut set lies over one piece. -/
theorem subset_pieceSet_of_isPreconnected {K : Set W} (hK : IsPreconnected K)
    (hKS : K ⊆ p ⁻¹' C.surface) {e : Piece (p w₀) C.surface}
    (hne : (K ∩ hp.pieceSet w₀ e).Nonempty) : K ⊆ hp.pieceSet w₀ e := by
  obtain ⟨x, hx, hxS, hxe⟩ := hne
  have := isPreconnected_iff_preconnectedSpace.1 hK
  let f : K → Piece (p w₀) C.surface := fun z => hp.pieceAt w₀ C.surface z (hKS z.2)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((C.isOpen_slab hp w₀ _).mem_nhds (show z.1 ∈ C.slab hp w₀ (f z) from
        ⟨C.surface_subset_range (hKS z.2), C.edgeOver_of_mem hp w₀ (hKS z.2)⟩))] with y ⟨hy, hye⟩
    exact (C.edgeOver_of_mem hp w₀ (hKS y.2)).symm.trans hye
  exact fun z hz => ⟨hKS hz, (hf.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨x, hx⟩).trans hxe⟩

/-- **At most one edge is crossed.** -/
theorem subsingleton_crossed {U : Set W} (hU : IsPreconnected (U ∩ p ⁻¹' C.surface)) :
    {e : Piece (p w₀) C.surface | (U ∩ hp.pieceSet w₀ e).Nonempty}.Subsingleton := by
  rintro e ⟨z, hz, he⟩ e' ⟨y, hy, he'⟩
  obtain ⟨h, h'⟩ := C.subset_pieceSet_of_isPreconnected hp w₀ hU inter_subset_right
    ⟨z, ⟨hz, he.1⟩, he⟩ ⟨hy, he'.1⟩
  exact h'.symm.trans he'.2

/-- A crossed edge is crossed in a connected set. -/
theorem isPreconnected_inter_pieceSet {U : Set W} (hU : IsPreconnected (U ∩ p ⁻¹' C.surface))
    (e : Piece (p w₀) C.surface) : IsPreconnected (U ∩ hp.pieceSet w₀ e) := by
  by_cases hne : (U ∩ hp.pieceSet w₀ e).Nonempty
  · obtain ⟨z, hz, he⟩ := hne
    have hsub := C.subset_pieceSet_of_isPreconnected hp w₀ hU inter_subset_right
      ⟨z, ⟨hz, he.1⟩, he⟩
    rwa [show U ∩ hp.pieceSet w₀ e = U ∩ p ⁻¹' C.surface from
      Subset.antisymm (fun y hy => ⟨hy.1, hy.2.1⟩) fun y hy => ⟨hy.1, hsub hy⟩]
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact isPreconnected_empty

omit [LocallyPathConnectedSpace W] in
/-- A face with a section of the cover is crossed in a connected set when it is so below. -/
theorem isPreconnected_image_inter_preimage {F : Set M} {σ : M → W} (hσ : ContinuousOn σ F)
    (hpσ : ∀ x ∈ F, p (σ x) = x) (hF : IsPreconnected (F ∩ C.surface)) :
    IsPreconnected (σ '' F ∩ p ⁻¹' C.surface) := by
  have h : σ '' F ∩ p ⁻¹' C.surface = σ '' (F ∩ C.surface) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hS⟩
      exact ⟨x, ⟨hx, by rwa [mem_preimage, hpσ x hx] at hS⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hS⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rwa [mem_preimage, hpσ x hx]⟩
  rw [h]
  exact hF.image σ (hσ.mono inter_subset_left)

end Canon.TwoSidedCut

end
