/-
Product ends under a change of the embedding of a drawing.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.Bordism.Collar

/-!
# Product ends of changed embeddings

A product end depends only on the embedding of the drawing near its point of the face, at the
points that go near the marked point.

## Main results

* `DGGPR.IsProductEnd.transfer`: a product end of one embedding is one of another.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Manifold

noncomputable section

universe u

namespace DGGPR

variable {C : Type u} {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  {c : EuclideanHalfSpace 1 × F.carrier → X} {N N' : Set (ℝ × ℝ × ℝ)} {φ φ' : ℝ × ℝ × ℝ → X}
  {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}

/-- A product end stays one for an embedding which agrees with the given one near its point of
the face, at the points that go off a closed set missing the marked point. -/
theorem IsProductEnd.transfer (hc : Topology.IsOpenEmbedding c) (hφ : ContinuousOn φ N)
    (h : IsProductEnd c N φ top a p) {O : Set (ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ)) {P : Set F.carrier} (hP : IsClosed P)
    (hp : p.pt ∉ P)
    (hN' : ∀ z ∈ O, z ∈ N → z.2.2 ∈ Ioo (0 : ℝ) 1 → ∀ (u : ℝ) (y : F.carrier), y ∉ P →
      φ z = c (halfLineMk u, y) → z ∈ N' ∧ φ' z = φ z) :
    IsProductEnd c N' φ' top a p := by
  obtain ⟨hcol, hpos, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  have hu : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hgc : ContinuousOn g U := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => c (halfLineMk (δ / 2), g q)) U := by
      refine (hφ.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (continuous_const (y := k (δ / 2))))).continuousOn fun q hqU => (hq q hqU _ hu).1).congr
        fun q hqU => ((hq q hqU _ hu).2).symm
    exact continuous_snd.comp_continuousOn (hc.isInducing.continuousOn_iff.2 h1)
  have hJ : (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) ⁻¹' O ∈ 𝓝 (a.1, level top) :=
    (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)).continuousAt hO
  obtain ⟨U₁, hU₁, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hJ
  obtain ⟨U₂, hU₂s, hU₂, haU₂⟩ := mem_nhds_iff.1 hU₁
  obtain ⟨δ', hδ', hkV⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hklim hV)
  refine ⟨hcol, hpos, g, k, U ∩ g ⁻¹' Pᶜ ∩ U₂, min δ δ',
    (hgc.isOpen_inter_preimage hU hP.isOpen_compl).inter hU₂,
    ⟨⟨haU, by rw [mem_preimage, hg]; exact hp⟩, haU₂⟩, lt_min hδ hδ',
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hklim, hg, hdg,
    fun q hqU u hu => ?_⟩
  have hu' : u ∈ Ioo 0 δ := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have hzO : (q.1, q.2, k u) ∈ O :=
    hUV (show (q, k u) ∈ U₁ ×ˢ V from ⟨hU₂s hqU.2, hkV ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩⟩)
  obtain ⟨h1, h2⟩ := hq q hqU.1.1 u hu'
  obtain ⟨h3, h4⟩ := hN' _ hzO h1 (hk01 u hu') u (g q) hqU.1.2 h2
  exact ⟨h3, h4.trans h2⟩

end DGGPR

end
