import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameSupport
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Graphs with the same legs in a disc

Two graphs that agree outside a set, with the same legs in a disc, agree outside the disc as soon as
they have the same points and vertices there, whose half-edges begin along the same paths: one
vertex in the disc in place of either part makes them graphs with the same points.

## Main results

* `BordismPresentation.StringNets.agreeOutside_of_hasLegs`: the agreement outside the disc.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

theorem SameStart.trans {S : Type s} {γ γ' γ'' : ℝ → S} (h : SameStart γ γ')
    (h' : SameStart γ' γ'') : SameStart γ γ'' := by
  obtain ⟨ε, hε, χ, h0, hm, hc, hI, he⟩ := h.exists_time
  obtain ⟨ε', hε', χ', h0', hm', hc', hI', he'⟩ := h'.exists_time
  have hl : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.1.le⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1
    (hc 0 hl (h0.symm ▸ Iio_mem_nhds hε'.1 : Iio ε' ∈ 𝓝 (χ 0)))
  have hr : min ε (δ / 2) ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hε.1 (half_pos hδ), (min_le_left _ _).trans hε.2⟩
  have hsub : Icc 0 (min ε (δ / 2)) ⊆ Icc 0 ε := Icc_subset_Icc_right (min_le_left _ _)
  have hχ : MapsTo χ (Icc 0 (min ε (δ / 2))) (Icc 0 ε') := fun t ht => by
    refine ⟨(hI (hsub ht)).1, (hb ⟨?_, hsub ht⟩ : χ t < ε').le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  exact ⟨_, hr, id, χ' ∘ χ, ⟨rfl, strictMonoOn_id, continuousOn_id, fun t ht =>
    ⟨ht.1, ht.2.trans hr.2⟩⟩, ⟨by simp [h0, h0'], hm'.comp (hm.mono hsub) hχ,
      hc'.comp (hc.mono hsub) hχ, hI'.comp hχ⟩, fun t ht => by
        rw [Function.comp_apply, he' _ (hχ ht), he t (hsub ht), id]⟩

/-- A path that begins like a part of another one. -/
theorem SameStart.of_time {S : Type s} {γ γ' : ℝ → S} (h : ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ χ : ℝ → ℝ,
    χ 0 = 0 ∧ StrictMonoOn χ (Icc 0 ε) ∧ ContinuousOn χ (Icc 0 ε) ∧ MapsTo χ (Icc 0 ε) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) ε, γ' (χ t) = γ t) : SameStart γ γ' := by
  obtain ⟨ε, hε, χ, h0, hm, hc, hI, he⟩ := h
  exact ⟨ε, hε, id, χ, ⟨rfl, strictMonoOn_id, continuousOn_id, fun t ht => ⟨ht.1, ht.2.trans hε.2⟩⟩,
    ⟨h0, hm, hc, hI⟩, fun t ht => (he t ht).symm⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The points of a star in its piece. -/
theorem support_inter_of_isStar {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} (hQ : Convex ℝ Q)
    (hQc : IsClosed Q) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hs : G.IsStar h Q v m q) :
    G.support ∩ h '' Q = insert (h m) (⋃ z ∈ q, h '' segment ℝ m z) := by
  obtain ⟨hm, hfr, hlen, hv, hleg, hone, hsub⟩ := hs
  apply subset_antisymm
  · rintro x ⟨⟨w, rfl⟩ | hx, hxQ⟩
    · exact .inl (hone w hxQ ▸ hv)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, hx⟩ := hsub e t ht hxQ
      exact .inr (mem_iUnion₂.2 ⟨z, hz, hx⟩)
  · refine insert_subset ⟨.inl ⟨v, hv⟩, mem_image_of_mem h (interior_subset hm)⟩
      (iUnion₂_subset fun z hz => ?_)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, mem_image_of_mem h
      (hQ.segment_subset (interior_subset hm) (hQc.frontier_subset (hfr z hz)) hy)⟩
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
    have hi' : i < (G.halfEdges v).length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨ψ, -, -, -, hI, he⟩ := hleg i _ z (List.getElem?_eq_getElem hi') hi
    rw [← he t ht]
    refine .inr (mem_iUnion.2 ⟨_, _, ?_, rfl⟩)
    have := hI ht
    cases (G.halfEdges v)[i].2
    · exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
    · exact this

/-- Two vertices have the same colours, and their half-edges begin along the same paths. -/
def SameStar (G G' : GraphData C S) (v : Fin G.numVertices) (v' : Fin G'.numVertices) : Prop :=
  ∃ he : G.ends v = G'.ends v', G.vertexColour v ≫ castLine he = G'.vertexColour v' ∧
    ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
      SameStart (G.germ a) (G'.germ a')

theorem SameStar.symm {G G' : GraphData C S} {v : Fin G.numVertices} {v' : Fin G'.numVertices}
    (h : SameStar G G' v v') : SameStar G' G v' v :=
  let ⟨he, hc, hg⟩ := h
  ⟨he.symm, by rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id],
    fun i a' a ha' ha => (hg i a a' ha ha').symm⟩

theorem SameStar.trans {G G' G'' : GraphData C S} {v : Fin G.numVertices}
    {v' : Fin G'.numVertices} {v'' : Fin G''.numVertices} (h : SameStar G G' v v')
    (h' : SameStar G' G'' v' v'') : SameStar G G'' v v'' := by
  obtain ⟨he, hc, hg⟩ := h
  obtain ⟨he', hc', hg'⟩ := h'
  refine ⟨he.trans he', by rw [← hc', ← hc, Category.assoc, eqToHom_trans],
    fun i a a'' ha ha'' => ?_⟩
  have hi : i < (G'.halfEdges v').length := by
    have := congrArg List.length he
    simp only [GraphData.ends, List.length_map] at this
    exact this ▸ (List.getElem?_eq_some_iff.1 ha).1
  exact (hg i a _ ha (List.getElem?_eq_getElem hi)).trans
    (hg' i _ a'' (List.getElem?_eq_getElem hi) ha'')

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {K : Set S}

/-- Vertices at one point where two graphs agree. -/
theorem SameStar.of_agreeOutside {G : GraphData C S} (G' : ColouredGraph C σ U')
    (ha : G.AgreeOutside G'.toGraphData K) {v : Fin G.numVertices} {v' : Fin G'.numVertices}
    (hv : G.vertex v = G'.vertex v') (hK : G.vertex v ∉ K) : SameStar G G'.toGraphData v v' := by
  obtain ⟨w, hw, he, hc, hg⟩ := ha.1.2 v hK
  obtain rfl := G'.vertex_injective (hw.trans hv)
  refine ⟨he, hc, fun i a a' ha ha' => .of_time ?_⟩
  obtain ⟨a'', ha'', h⟩ := hg i a ha
  obtain rfl := Option.some.inj (ha''.symm.trans ha')
  exact h

variable [T2Space S] {h : ℂ → S} {L : List (Leg C)}

/-- **Graphs with the same legs in a disc** agree outside it when they have the same points and
vertices there. -/
theorem agreeOutside_of_hasLegs (G G' : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    (c : 𝟙_ C ⟶ legsObj L) (H : HasLegs G.toGraphData h unitSquare L)
    (H' : HasLegs G'.toGraphData h unitSquare L)
    (hs : G.support \ h '' unitSquare = G'.support \ h '' unitSquare)
    (hr : range G.vertex \ h '' unitSquare = range G'.vertex \ h '' unitSquare)
    (hv : ∀ v v', G.vertex v = G'.vertex v' → G.vertex v ∉ h '' unitSquare →
      SameStar G.toGraphData G'.toGraphData v v') :
    G.AgreeOutside G'.toGraphData (h '' unitSquare) := by
  have hD : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  obtain ⟨G₁, v₁, E₁, hR₁, ha₁, hs₁⟩ := exists_replacement G hd isPiece_unitSquare H
    squareCentre_mem_interior c
  obtain ⟨G₂, v₂, E₂, hR₂, ha₂, hs₂⟩ := exists_replacement G' hd isPiece_unitSquare H'
    squareCentre_mem_interior c
  have hsupp : ∀ {A B : ColouredGraph C σ U}, A.AgreeOutside B.toGraphData (h '' unitSquare) →
      A.support \ h '' unitSquare = B.support \ h '' unitSquare := fun ha =>
    subset_antisymm (fun x hx => ⟨support_sdiff_subset hD ha.1 hx, hx.2⟩)
      fun x hx => ⟨support_sdiff_subset hD ha.2 hx, hx.2⟩
  have hrange : ∀ {A B : ColouredGraph C σ U}, A.AgreeOutside B.toGraphData (h '' unitSquare) →
      range A.vertex \ h '' unitSquare = range B.vertex \ h '' unitSquare := by
    have key : ∀ {A B : ColouredGraph C σ U},
        A.OccursOutside B.toGraphData (h '' unitSquare) →
        range A.vertex \ h '' unitSquare ⊆ range B.vertex \ h '' unitSquare := by
      rintro A B ha _ ⟨⟨v, rfl⟩, hv⟩
      obtain ⟨w, hw, -⟩ := ha.2 v hv
      exact ⟨⟨w, hw⟩, hv⟩
    exact fun {A B} ha => subset_antisymm (key ha.1) (key ha.2)
  have hin : ∀ {A : ColouredGraph C σ U} {v : Fin A.numVertices},
      A.IsStar h unitSquare v squareCentre (L.map Leg.point) →
      range A.vertex ∩ h '' unitSquare = {h squareCentre} := by
    intro A v hs
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨v, hs.2.2.2.1⟩,
      mem_image_of_mem h (interior_subset hs.1)⟩)
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact hs.2.2.2.2.2.1 w hw ▸ hs.2.2.2.1
  have key : G₁.AgreeOutside G₂.toGraphData ∅ := by
    refine agreeOutside_of_support_eq G₁ G₂ ?_ ?_ fun v v' e => ?_
    · rw [← sdiff_union_inter G₁.support (h '' unitSquare), ← hsupp ha₁, hs, hsupp ha₂,
        support_inter_of_isStar isPiece_unitSquare.convex isPiece_unitSquare.isClosed hs₁,
        ← support_inter_of_isStar isPiece_unitSquare.convex isPiece_unitSquare.isClosed hs₂,
        sdiff_union_inter]
    · rw [← sdiff_union_inter (range G₁.vertex) (h '' unitSquare), ← hrange ha₁, hr, hrange ha₂,
        hin hs₁, ← hin hs₂, sdiff_union_inter]
    · by_cases hvD : G₁.vertex v ∈ h '' unitSquare
      · obtain rfl := hs₁.2.2.2.2.2.1 v hvD
        obtain rfl := hs₂.2.2.2.2.2.1 v' (e ▸ hvD)
        obtain ⟨he₁, hc₁⟩ := hR₁.colour_new
        obtain ⟨he₂, hc₂⟩ := hR₂.colour_new
        refine ⟨he₁.trans he₂.symm, ?_, fun i a a' ha ha' => ?_⟩
        · rw [← cancel_mono (castLine he₂), hc₂, ← hc₁, Category.assoc, eqToHom_trans]
        · obtain ⟨z, hz⟩ : ∃ z, (L.map Leg.point)[i]? = some z := by
            have : i < (L.map Leg.point).length :=
              hs₁.2.2.1.symm ▸ (List.getElem?_eq_some_iff.1 ha).1
            exact ⟨_, List.getElem?_eq_getElem this⟩
          obtain ⟨ψ, h0, hm, hc, hI, hg⟩ := hs₁.2.2.2.2.1 i a z ha hz
          obtain ⟨ψ', h0', hm', hc', hI', hg'⟩ := hs₂.2.2.2.2.1 i a' z ha' hz
          exact ⟨1, ⟨one_pos, le_rfl⟩, ψ, ψ', ⟨h0, hm, hc, hI⟩, ⟨h0', hm', hc', hI'⟩,
            fun t ht => (hg t ht).trans (hg' t ht).symm⟩
      · obtain ⟨w, hw, -⟩ := ha₁.2.2 v hvD
        obtain ⟨w', hw', -⟩ := ha₂.2.2 v' (e ▸ hvD)
        have h1 : SameStar G₁.toGraphData G.toGraphData v w :=
          .of_agreeOutside G ⟨ha₁.2, ha₁.1⟩ hw.symm hvD
        have h2 : SameStar G'.toGraphData G₂.toGraphData w' v' :=
          .of_agreeOutside G₂ ha₂ hw' (hw' ▸ e ▸ hvD)
        exact (h1.trans (hv w w' (hw.trans (e.trans hw'.symm)) (hw ▸ hvD))).trans h2
  exact AgreeOutside.trans ha₁ (AgreeOutside.trans (AgreeOutside.of_support key (by simp) (by simp))
    ⟨ha₂.2, ha₂.1⟩)

end BordismPresentation.StringNets
