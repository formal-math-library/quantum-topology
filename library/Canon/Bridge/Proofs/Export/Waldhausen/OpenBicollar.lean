/-
An open bicollar inside the closed bicollar of a compact subspace.
-/
import Canon.Manifold3.TwoSided
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Topology.Compactness.Compact

/-!
# Open bicollars of compact two-sided subspaces

In any space a compact two-sided subset has an open bicollar: a thin open part of the closed one.

## Main results

* `Export.isTwoSided_other_of_isCompact`
-/

noncomputable section

open Set Function Topology

namespace Export

/-- A compact two-sided subset of any space has an open bicollar. -/
theorem isTwoSided_other_of_isCompact {M : Type*} [TopologicalSpace M] {S : Set M}
    (hS : IsCompact S) (h2 : Manifold3.IsTwoSided S) : Canon.IsTwoSided S := by
  obtain ⟨h, hh, h0, hn, -⟩ := h2
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let z : Icc (-1 : ℝ) 1 := ⟨0, by simp⟩
  set O := h ⁻¹' interior (range h)
  have hO : IsOpen O := isOpen_interior.preimage hh.continuous
  have hz : (univ : Set S) ×ˢ {z} ⊆ O := by
    rintro ⟨x, t⟩ ⟨-, rfl⟩
    rw [mem_preimage, h0 x z rfl]
    exact subset_interior_iff_mem_nhdsSet.2 hn x.2
  obtain ⟨u, v, -, hv, hu, hzv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv z (hzv rfl)
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hmem : ∀ t : Ioo (-1 : ℝ) 1, δ * t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h1 : |δ * (t : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_one₀ (min_le_right _ _) (abs_nonneg _) (abs_le.2 ⟨t.2.1.le, t.2.2.le⟩)
    exact abs_le.1 h1
  let φ : S × Ioo (-1 : ℝ) 1 → S × Icc (-1 : ℝ) 1 := fun p => (p.1, ⟨δ * p.2, hmem p.2⟩)
  have hφe : IsEmbedding φ := by
    refine IsEmbedding.id.prodMap (g := fun t : Ioo (-1 : ℝ) 1 =>
      (⟨δ * t, hmem t⟩ : Icc (-1 : ℝ) 1)) ?_
    exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.mulLeft₀ δ hδ.ne').isEmbedding.comp IsEmbedding.subtypeVal)
  have hran : range φ = {p | |(p.2 : ℝ)| < δ} := by
    ext ⟨x, s⟩
    constructor
    · rintro ⟨⟨y, t⟩, hyt⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hyt
      show |δ * (t : ℝ)| < δ
      rw [abs_mul, abs_of_pos hδ]
      exact mul_lt_of_lt_one_right hδ (abs_lt.2 t.2)
    · intro hs
      refine ⟨(x, ⟨(s : ℝ) / δ, abs_lt.1 (by rwa [abs_div, abs_of_pos hδ, div_lt_one hδ])⟩),
        Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hδ.ne'))⟩
  have hφo : IsOpen (range φ) := hran ▸
    isOpen_lt (by fun_prop) continuous_const
  have hφO : range φ ⊆ O := fun p hp => huv ⟨hu (mem_univ _), hball (by
    rw [hran] at hp
    show |(p.2 : ℝ) - 0| < ε
    rw [sub_zero]
    exact hp.trans_le (min_le_left _ _))⟩
  refine ⟨h ∘ φ, ⟨hh.comp hφe, ?_⟩, fun x => h0 x _ (by simp)⟩
  obtain ⟨G, hG, hGh⟩ := hh.isInducing.isOpen_iff.1 hφo
  have hr : range (h ∘ φ) = G ∩ interior (range h) := by
    rw [range_comp, ← hGh, image_preimage_eq_inter_range]
    refine Subset.antisymm ?_ (inter_subset_inter_right _ interior_subset)
    rintro _ ⟨hy, p, rfl⟩
    exact ⟨hy, hφO (hGh ▸ hy)⟩
  exact hr ▸ hG.inter isOpen_interior

end Export
