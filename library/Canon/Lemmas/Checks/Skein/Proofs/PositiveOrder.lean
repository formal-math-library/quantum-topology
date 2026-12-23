/-
The positive order of the ends of a stated tangle along a boundary edge.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Skein.MullerBasis

/-!
# The positive order along a boundary edge

In the positive order the heights of the ends over a boundary edge increase as one goes along the
edge in the direction of the orientation.  `Skein.StatedTangle.IsPositivelyOrdered` compares two
ends by a half-disc with both of them on its boundary side.  We show that there is such a half-disc
for any two points of a boundary edge, and that every edge is a line whose order is the one of the
half-discs.  So the positive order is the total order of the ends along each edge.

## Main results

* `Checks.PositiveOrder.exists_parametrisation`
* `Checks.PositiveOrder.isPositivelyOrdered_iff`
-/

open Set Topology Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

namespace Checks.PositiveOrder

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- On the boundary side of an embedded half-plane the points with the larger second coordinate come
first. -/
theorem boundaryPrecedes_bpt {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hinj : Function.Injective ψ) {a b : ℝ} (h : b < a) :
    BoundaryPrecedes o (ψ (bpt a)) (ψ (bpt b)) := by
  have hs := isOrientedHalfDisc_stretch (a := (a - b) / 2) (by linarith) ((a + b) / 2)
  refine ⟨ψ ∘ stretch ((a - b) / 2) ((a + b) / 2), ⟨hψ.1.comp hs.1,
    hψ.2.1.comp hs.2.1 (hψ.1.mdifferentiable (by simp)) (hs.1.mdifferentiable (by simp)),
    fun x hx y hy hxy => hs.2.2.1 hx hy (hinj hxy), fun x => ?_⟩, bpt 1,
    bpt_mem_standardHalfDisc (by norm_num), bpt (-1), bpt_mem_standardHalfDisc (by norm_num),
    bpt_val_zero _, bpt_val_zero _, by simp only [bpt_val_one]; norm_num, ?_, ?_⟩
  · rw [Function.comp_apply, hψ.2.2.2, stretch_val_zero]
  · rw [Function.comp_apply, stretch_bpt]
    congr 2
    ring
  · rw [Function.comp_apply, stretch_bpt]
    congr 2
    ring

/-- **The order along a boundary edge.**  A boundary component that is not compact, a boundary edge,
is a line, and a point comes before another one exactly when it does so on this line. -/
theorem exists_parametrisation [T2Space S] [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {x : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    (hnc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    ∃ β : ℝ → S, IsEmbedding β ∧ range β = connectedComponentIn ((𝓡∂ 2).boundary S) x ∧
      ∀ s t, BoundaryPrecedes o (β s) (β t) ↔ s < t := by
  obtain ⟨β, hβ, hβb, hβC⟩ := Export.exists_boundaryLine o hx hnc
  set C := connectedComponentIn ((𝓡∂ 2).boundary S) x
  have hC : ∀ s, β s ∈ C := fun s => hβC ▸ mem_range_self s
  have hasymm : ∀ s t, BoundaryPrecedes o (β s) (β t) → ¬ BoundaryPrecedes o (β t) (β s) :=
    fun s t => BoundaryDirection.not_boundaryPrecedes_symm (by
      rwa [← connectedComponentIn_eq (hC s)])
  -- a compact part of the edge lies on the boundary side of one embedded half-plane
  have key : ∀ a b : ℝ, a ≤ b →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → BoundaryPrecedes o (β s) (β t)) ∨
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → BoundaryPrecedes o (β t) (β s) := by
    intro a b hab
    obtain ⟨ψ, hψ, -, hr⟩ := Export.exists_openEdgeChart o isOpen_univ (hβb a) (mem_univ _)
      (finite_singleton (β b)) (K := C) isPreconnected_connectedComponentIn
      (fun y hy => ⟨mem_univ _, connectedComponentIn_subset _ _ hy⟩) (hC a)
      (singleton_subset_iff.2 (hC b))
    have hψ' := Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ
    have hf : IsEmbedding fun u => ψ (bpt u) := hψ.1.isEmbedding.comp
      (Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1) (g := bpt)
        bpt_val_one ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) continuous_bpt)
    have ha := Export.exists_bpt_eq hψ (hβb a) (hr (mem_insert _ _))
    have hsub : Icc a b ⊆ β ⁻¹' range fun u => ψ (bpt u) := by
      refine (IsPreconnected.ordConnected (hβ.isInducing.isPreconnected_image.1 ?_)).out ha
        (Export.exists_bpt_eq hψ (hβb b) (hr (mem_insert_of_mem _ rfl)))
      rw [image_preimage_eq_of_subset]
      · exact isPreconnected_range hf.continuous
      · rw [hβC, show C = _ from connectedComponentIn_eq (hC a)]
        exact (isPreconnected_range hf.continuous).subset_connectedComponentIn ha
          (range_subset_iff.2 fun u => (hψ'.2.2.2 _).2 (bpt_val_zero u))
    choose! g hg using hsub
    have hgc : ContinuousOn g (Icc a b) := hf.isInducing.continuousOn_iff.2
      (hβ.continuous.continuousOn.congr fun s hs => hg hs)
    have hgi : InjOn g (Icc a b) := fun s hs t ht h => hβ.injective (by rw [← hg hs, ← hg ht, h])
    rcases hgc.strictMonoOn_of_injOn_Icc' hab hgi with h | h
    · refine .inr fun s hs t ht hst => ?_
      rw [← hg hs, ← hg ht]
      exact boundaryPrecedes_bpt hψ' hψ.1.injective (h hs ht hst)
    · refine .inl fun s hs t ht hst => ?_
      rw [← hg hs, ← hg ht]
      exact boundaryPrecedes_bpt hψ' hψ.1.injective (h hs ht hst)
  -- so the direction is the same everywhere
  have hmem : ∀ s t : ℝ, s < t → ({0, 1, s, t} : Set ℝ) ⊆ Icc (min s 0) (max t 1) := by
    rintro s t hst r (rfl | rfl | rfl | rfl)
    · exact ⟨min_le_right _ _, zero_le_one.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans zero_le_one, le_max_right _ _⟩
    · exact ⟨min_le_left _ _, hst.le.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans hst.le, le_max_left _ _⟩
  have hiff : ∀ β' : ℝ → S, (∀ s t, BoundaryPrecedes o (β' s) (β' t) →
      ¬ BoundaryPrecedes o (β' t) (β' s)) → (∀ s t, s < t → BoundaryPrecedes o (β' s) (β' t)) →
      ∀ s t, BoundaryPrecedes o (β' s) (β' t) ↔ s < t := by
    refine fun β' h1 h2 s t => ⟨fun h => ?_, h2 s t⟩
    rcases lt_trichotomy s t with h' | rfl | h'
    exacts [h', absurd h (h1 _ _ h), absurd h (h1 _ _ (h2 _ _ h'))]
  by_cases H : BoundaryPrecedes o (β 0) (β 1)
  · refine ⟨β, hβ, hβC, hiff β hasymm fun s t hst => ?_⟩
    have hm := hmem s t hst
    rcases key _ _ ((min_le_left s 0).trans (hst.le.trans (le_max_left t 1))) with h | h
    · exact h s (hm (by simp)) t (hm (by simp)) hst
    · exact absurd H (hasymm _ _ (h 0 (hm (by simp)) 1 (hm (by simp)) one_pos))
  · refine ⟨β ∘ Neg.neg, hβ.comp (Homeomorph.neg ℝ).isEmbedding, by
      rw [neg_surjective.range_comp, hβC], hiff _ (fun s t => hasymm _ _) fun s t hst => ?_⟩
    have hm := hmem (-t) (-s) (neg_lt_neg hst)
    rcases key _ _ ((min_le_left (-t) 0).trans ((neg_lt_neg hst).le.trans (le_max_left (-s) 1)))
      with h | h
    · exact absurd (h 0 (hm (by simp)) 1 (hm (by simp)) one_pos) H
    · exact h (-t) (hm (by simp)) (-s) (hm (by simp)) (neg_lt_neg hst)

/-- **The positive order.**  Let no boundary component of the surface be compact.  A stated tangle
is positively ordered exactly when its heights increase along every boundary edge, run through in
the direction of the orientation. -/
theorem isPositivelyOrdered_iff [T2Space S] [SecondCountableTopology S]
    (hS : ∀ x ∈ (𝓡∂ 2).boundary S, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x))
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    T.IsPositivelyOrdered o ↔ ∀ x ∈ (𝓡∂ 2).boundary S, ∀ β : ℝ → S, IsEmbedding β →
      range β = connectedComponentIn ((𝓡∂ 2).boundary S) x →
      (∀ s t, s < t → BoundaryPrecedes o (β s) (β t)) →
      ∀ s t h k, s < t → (β s, h) ∈ T.1.1 → (β t, k) ∈ T.1.1 → h < k := by
  refine ⟨fun hT x _ β _ _ hβ s t h k hst hs ht => hT _ hs _ ht (hβ s t hst),
    fun H p hp q hq hpq => ?_⟩
  have hmem : p.1 ∈ (𝓡∂ 2).boundary S ∧ q.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) p.1 := by
    obtain ⟨ψ, hψ, a, -, b, -, ha, hb, -, hp, hq⟩ := hpq
    rw [← hp, ← hq]
    refine ⟨(hψ.2.2.2 a).2 ha, (isPreconnected_range (hψ.1.continuous.comp
      continuous_bpt)).subset_connectedComponentIn ⟨a.1 1, ?_⟩
      (range_subset_iff.2 fun u => (hψ.2.2.2 _).2 (bpt_val_zero u)) ⟨b.1 1, ?_⟩⟩
    · rw [Function.comp_apply, ← eq_bpt ha]
    · rw [Function.comp_apply, ← eq_bpt hb]
  obtain ⟨β, hβ, hβr, hβo⟩ := exists_parametrisation o hmem.1 (hS _ hmem.1)
  obtain ⟨s, hs⟩ : p.1 ∈ range β := hβr ▸ mem_connectedComponentIn hmem.1
  obtain ⟨t, ht⟩ : q.1 ∈ range β := hβr ▸ hmem.2
  exact H p.1 hmem.1 β hβ hβr (fun s t => (hβo s t).2) s t p.2 q.2
    ((hβo s t).1 (by rwa [hs, ht])) (by rwa [hs]) (by rwa [ht])

end Checks.PositiveOrder
