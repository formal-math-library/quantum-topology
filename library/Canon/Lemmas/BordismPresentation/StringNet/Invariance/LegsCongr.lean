import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Legs of graphs that agree off the frontier

Graphs which agree outside a closed set that misses the frontier of a piece have the same legs in
the piece.

## Main results

* `BordismPresentation.StringNets.IsLegAt.of_occursOutside`: one leg.
* `BordismPresentation.StringNets.HasLegs.of_agreeOutside`: the legs are the same.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}
  {K : Set S}

/-- **A leg outside the set in which two graphs differ** is a leg of the other graph. -/
theorem IsLegAt.of_occursOutside {G : ColouredGraph C σ U} {G' : GraphData C S} (hK : IsClosed K)
    (ho : G.toGraphData.OccursOutside G' K) {x : Leg C} (hx : IsLegAt G.toGraphData h Q x)
    (hxK : h x.point ∉ K) : IsLegAt G' h Q x := by
  obtain ⟨e, τ, hτ, he, hc, hev⟩ := hx
  have hcont : ContinuousAt (G.edge e) τ :=
    (continuousOn_graph_edge G e).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hnear : ∀ᶠ t in 𝓝 τ, t ∈ Icc (0 : ℝ) 1 ∧ G.edge e t ∉ K ∧
      (t ≠ τ → (G.edge e t ∈ h '' Q ↔ (t < τ ↔ x.colour.2 = true))) := by
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2, hcont.eventually (hK.isOpen_compl.mem_nhds
      (show G.edge e τ ∉ K by rwa [he])), eventually_nhdsWithin_iff.1 hev] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hI : ∀ t ∈ Icc (τ - δ / 2) (τ + δ / 2), dist t τ < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hab : τ - δ / 2 < τ + δ / 2 := by linarith
  have hτI : τ ∈ Ioo (τ - δ / 2) (τ + δ / 2) := ⟨by linarith, by linarith⟩
  have hl := left_mem_Icc.2 hab.le
  have hr := right_mem_Icc.2 hab.le
  obtain ⟨e', ψ, hce, hm, hψc, hψm, hψ⟩ := ho.1 e _ (hball (hI _ hl)).1 _ (hball (hI _ hr)).1 hab
    fun t ht => (hball (hI t ht)).2.1
  have hlt : ψ (τ - δ / 2) < ψ τ := hm hl (Ioo_subset_Icc_self hτI) hτI.1
  have hgt : ψ τ < ψ (τ + δ / 2) := hm (Ioo_subset_Icc_self hτI) hr hτI.2
  refine ⟨e', ψ τ, ⟨(hψm hl).1.trans_lt hlt, hgt.trans_le (hψm hr).2⟩,
    (hψ τ (Ioo_subset_Icc_self hτI)).trans he, hce.trans hc, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hlt hgt), self_mem_nhdsWithin] with t' ht' hne
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hab.le hψc ht'
  rw [hψ t (Ioo_subset_Icc_self ht), hm.lt_iff_lt (Ioo_subset_Icc_self ht)
    (Ioo_subset_Icc_self hτI)]
  exact (hball (hI t (Ioo_subset_Icc_self ht))).2.2 fun e => hne (e ▸ rfl)

/-- **Graphs that agree off the frontier have the same legs.** -/
theorem HasLegs.of_agreeOutside {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U')
    (hK : IsClosed K) (ha : G.toGraphData.AgreeOutside G'.toGraphData K)
    (hdis : Disjoint (h '' frontier Q) K) (H : HasLegs G.toGraphData h Q L) :
    HasLegs G'.toGraphData h Q L := by
  have hout : ∀ {z}, z ∈ frontier Q → h z ∉ K := fun hz =>
    disjoint_left.1 hdis (mem_image_of_mem h hz)
  refine ⟨H.mem_frontier,
    fun x hx => (H.isLegAt x hx).of_occursOutside hK ha.1 (hout (H.mem_frontier x hx)), H.nodup,
    H.isCcw, fun z hz hzG => H.exists_leg z hz (support_sdiff_subset hK ha.2 ⟨hzG, hout hz⟩),
    fun z hz v hv => ?_⟩
  obtain ⟨w, hw, -⟩ := ha.2.2 v (hv ▸ hout hz)
  exact H.vertex_ne z hz w (hw.trans hv)

end BordismPresentation.StringNets
