/-
Ribbon graphs in bordisms with neighbourhoods that avoid a closed set.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.Lemmas.Manifold.HalfLine

/-!
# Smaller neighbourhoods of ribbon graphs

The neighbourhood of a ribbon graph in a bordism can be made to avoid any closed set that
contains no point of the graph and no point of the two ends, without changing the figure.

## Main results

* `DGGPR.CobordismGraph.exists_figure_eq_forall_chart_notMem`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- A product end whose collar starts outside a closed set has a piece outside of it. -/
theorem IsProductEnd.avoid {F : ClosedOrientedManifold 2} {X : Type*} [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c) {K : Set X} (hK : IsClosed K)
    (hcK : ∀ y, c (halfLineMk 0, y) ∉ K) {N N' : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    (hN : ∀ p ∈ N, φ p ∉ K → p ∈ N') {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C F} (h : IsProductEnd c N φ top a p) : IsProductEnd c N' φ top a p := by
  obtain ⟨hcol, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Metric.ball (0 : ℝ) ε, ∀ y,
      c (halfLineMk u, y) ∉ K := by
    have hopen : IsOpen ((fun q : ℝ × F.carrier => c (halfLineMk q.1, q.2)) ⁻¹' Kᶜ) :=
      hK.isOpen_compl.preimage
        (hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨A, B, hA, -, h0, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_univ (X := F.carrier)) hopen (by
        rintro ⟨t, y⟩ ⟨ht, -⟩
        obtain rfl : t = 0 := ht
        exact hcK y)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA 0 (h0 rfl)
    exact ⟨ε, hε, fun u hu y => hAB (Set.mk_mem_prod (hball hu) (hB (mem_univ y)))⟩
  refine ⟨hcol, hs, g, k, U, min δ ε, hU, haU, lt_min hδ hε,
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hklim, hg, hdg,
    fun q hqU u hu => ?_⟩
  have h1 := hq q hqU u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  refine ⟨hN _ h1.1 ?_, h1.2⟩
  rw [h1.2]
  refine hεK u ?_ _
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hu.1]
  exact hu.2.trans_le (min_le_right _ _)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface}

/-- A graph has a copy with the same figure and the same drawing on a neighbourhood whose image
avoids a given closed set, if that set misses the graph and the two ends. -/
theorem exists_figure_eq_forall_chart_notMem (T : CobordismGraph (S := S) (S' := S') W)
    {K : Set W.carrier} (hK : IsClosed K) (hT : Disjoint K T.support)
    (hin : ∀ y, W.inEnd y ∉ K) (hout : ∀ y, W.outEnd y ∉ K) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.figure = T.figure ∧ ∀ h, ∀ q ∈ T'.nhd, T'.chart h q ∉ K := by
  set N : Set (ℝ × ℝ × ℝ) := ⋃ h, T.nhd ∩ T.chart h ⁻¹' Kᶜ with hN
  have hsub : N ⊆ T.nhd := iUnion_subset fun _ => inter_subset_left
  have hne : N.Nonempty → T.nhd.Nonempty := fun h => h.mono hsub
  have hmem : ∀ h, ∀ q ∈ T.nhd, T.chart h q ∉ K → q ∈ N := fun h q hq hqK =>
    mem_iUnion.2 ⟨h, hq, hqK⟩
  have hsupp : T.diagram.support ∩ openCube ⊆ N := fun q hq => by
    have h : T.nhd.Nonempty := ⟨q, T.support_subset_nhd hq⟩
    exact hmem h q (T.support_subset_nhd hq) fun hqK =>
      disjoint_left.1 hT hqK (Or.inl (Or.inl (mem_iUnion.2 ⟨h, q, hq, rfl⟩)))
  let T' : CobordismGraph (S := S) (S' := S') W :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := N
      chart := fun h => T.chart (hne h)
      isOpen_nhd := isOpen_iUnion fun h =>
        (T.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage T.isOpen_nhd hK.isOpen_compl
      support_subset_nhd := hsupp
      contMDiffOn_chart := fun h => (T.contMDiffOn_chart _).mono hsub
      injOn_chart := fun h => (T.injOn_chart _).mono hsub
      preservesAt_chart := fun h q hq => T.preservesAt_chart _ q (hsub hq)
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
        have hprod' := hprod.avoid W.continuous_inCollar hK hin (hmem h)
        obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩ := id hprod'
        exact ⟨p, hp, ⟨_, (hq a.1 haU (δ / 2) ⟨by linarith, by linarith⟩).1⟩, hprod'⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, hprod⟩ := T.marks_bottom p hp
        have hprod' := hprod.avoid W.continuous_inCollar hK hin (hmem h)
        obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩ := id hprod'
        exact ⟨a, ha, ⟨_, (hq a.1 haU (δ / 2) ⟨by linarith, by linarith⟩).1⟩, hprod'⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
        have hprod' := hprod.avoid W.continuous_outCollar hK hout (hmem h)
        obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩ := id hprod'
        exact ⟨p, hp, ⟨_, (hq a.1 haU (δ / 2) ⟨by linarith, by linarith⟩).1⟩, hprod'⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, hprod⟩ := T.marks_top p hp
        have hprod' := hprod.avoid W.continuous_outCollar hK hout (hmem h)
        obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩ := id hprod'
        exact ⟨a, ha, ⟨_, (hq a.1 haU (δ / 2) ⟨by linarith, by linarith⟩).1⟩, hprod'⟩ }
  refine ⟨T', Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_), fun h q hq => ?_⟩
  · rw [mem_figure_fst_iff, mem_figure_fst_iff]
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨hne h, w, hw, hc, rfl⟩
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨⟨w.1, hsupp ⟨T.diagram.mem_support_of_mem_figure_fst hw, hc⟩⟩, w, hw, hc, rfl⟩
  · rw [mem_figure_snd_iff, mem_figure_snd_iff]
    constructor
    · rintro ⟨h, w, hw, e, hs⟩
      exact ⟨hne h, w, hw, e, hs⟩
    · rintro ⟨h, _, ⟨c, rfl⟩, e, hs⟩
      have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨by simp, by simp⟩
      exact ⟨⟨T.diagram.plaque c (0, 0), hsupp ⟨Or.inr (mem_iUnion.2 ⟨c, (0, 0), h00, rfl⟩),
        T.diagram.plaque_mem_openCube c (0, 0) h00⟩⟩, _, ⟨c, rfl⟩, e, hs⟩
  · obtain ⟨h', -, hqK⟩ := mem_iUnion.1 hq
    exact hqK

end CobordismGraph

end DGGPR

end
