import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap

/-!
# Cutting the edges from the marked points

A graph with marked points agrees, outside short pieces of the edges from the marked points, with a
graph that misses these points.

## Main results

* `BordismPresentation.StringNets.exists_cutEnd`: the end at a one-valent vertex is cut off.
* `BordismPresentation.StringNets.IsMarkedGraph.exists_cut`: a graph off the marked points.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u a

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} [T2Space S]

/-- **The end at a one-valent vertex is cut off**, inside a given neighbourhood of the vertex. -/
theorem exists_cutEnd (G : ColouredGraph C σ U) {p : Fin G.numVertices}
    {a : Fin G.numEdges × Bool} (hp : G.halfEdges p = [a]) {O : Set S}
    (hO : O ∈ 𝓝 (G.vertex p)) :
    ∃ (G' : ColouredGraph C σ U) (K : Set S), IsClosed K ∧ K ⊆ G.support ∩ O ∧
      G.AgreeOutside G'.toGraphData K ∧ G'.support ⊆ G.support ∧ G.vertex p ∉ G'.support := by
  obtain ⟨g, hg, hs⟩ := G.star p
  obtain ⟨r, hr, hd, hsmall⟩ := exists_isEmbeddedDisc_homothety hg (hs.2.2.2.1 ▸ hO)
  replace hs := IsStar.shrink hg.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
  set h := fun w => g (squareCentre + r • (w - squareCentre))
  have hq : ((List.range (G.halfEdges p).length).map fun i : ℕ =>
      (⟨(i + 1 : ℝ) / ((G.halfEdges p).length + 1), 0⟩ : ℂ)) = [⟨1 / 2, 0⟩] := by
    simp [hp]
    norm_num
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def, hq] at hs
  let L : List (Leg C) := [⟨⟨1 / 2, 0⟩, (G.colour a.1, a.2)⟩]
  have he : G.ends p = L.map Leg.colour := by simp [GraphData.ends, hp, L]
  have hz : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ interior unitSquare := by
    rw [interior_unitSquare]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨G', v, -, -, ha, hs'⟩ := exists_replacement G hd isPiece_unitSquare
    (hasLegs_of_isStar G hd isPiece_unitSquare (L := L) he hs) hz (G.vertexColour p ≫ castLine he)
  have hcl : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  -- the new graph in the disc
  have hin : ∀ x ∈ G'.support, x ∈ h '' unitSquare →
      x ∈ h '' segment ℝ ⟨1 / 2, 1 / 4⟩ ⟨1 / 2, 0⟩ := by
    rintro x (⟨w, rfl⟩ | hx) hxd
    · rw [hs'.2.2.2.2.2.1 w hxd, hs'.2.2.2.1]
      exact mem_image_of_mem h (left_mem_segment ℝ _ _)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, h'⟩ := hs'.2.2.2.2.2.2 e t ht hxd
      obtain rfl : z = ⟨1 / 2, 0⟩ := by simpa [L] using hz
      exact h'
  have hsub : G'.support ⊆ G.support := by
    intro x hx
    by_cases hxd : x ∈ h '' unitSquare
    · obtain ⟨w, hw, rfl⟩ := hin x hx hxd
      obtain ⟨ψ, -, -, -, hI, hψ⟩ := hs.2.2.2.2.1 0 a ⟨1 / 2, 0⟩ (by rw [hp]; rfl) rfl
      have hw' : w ∈ segment ℝ squareCentre ⟨1 / 2, 0⟩ := by
        refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _) hw
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          apply Complex.ext <;> simp <;> norm_num⟩
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw'
      rw [← hψ t ht]
      refine edge_mem_support _ a.1 ?_
      cases a.2
      · exact ⟨sub_nonneg.2 (hI ht).2, sub_le_self 1 (hI ht).1⟩
      · exact hI ht
    · exact support_sdiff_subset hcl ha.2 ⟨hx, hxd⟩
  refine ⟨G', h '' unitSquare ∩ G.support, hcl.inter (isClosed_support G), ?_,
    agreeOutside_inter G G' hcl (isClosed_support G) ha
      (agreeOutside_of_support_subset subset_rfl hsub), hsub, fun hx => ?_⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, hx⟩
    exact ⟨hx, (hsmall w hw).2⟩
  · rw [hs.2.2.2.1] at hx
    have hc : squareCentre ∈ unitSquare := openUnitSquare_subset squareCentre_mem
    obtain ⟨w, hw, hwe⟩ := hin _ hx (mem_image_of_mem h hc)
    have hws : w ∈ unitSquare := isPiece_unitSquare.convex.segment_subset (interior_subset hz)
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ hw
    rw [hd.injOn hws hc hwe] at hw
    obtain ⟨b, c, hb, hc, hbc, e⟩ := hw
    have := congrArg Complex.im e
    simp at this
    linarith

/-- Near a vertex at which only one edge starts the graph is the beginning of this edge. -/
theorem exists_nhds_edge (G : ColouredGraph C σ U) {p : Fin G.numVertices} {e : Fin G.numEdges}
    (hp : G.halfEdges p = [(e, true)]) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ O ∈ 𝓝 (G.vertex p), G.support ∩ O ⊆ G.edge e '' Icc 0 t₀ := by
  have hcl : IsClosed (G.vertex '' {w | w ≠ p} ∪
      ((⋃ e' : {e' // e' ≠ e}, G.edge e' '' Icc (0 : ℝ) 1) ∪ G.edge e '' (Icc 0 1 ∩ Ici t₀))) :=
    (toFinite _).isClosed.union ((isClosed_iUnion_of_finite fun e' =>
      (isCompact_Icc.image_of_continuousOn (continuousOn_graph_edge G _)).isClosed).union
      ((isCompact_Icc.inter_right isClosed_Ici).image_of_continuousOn
        ((continuousOn_graph_edge G e).mono inter_subset_left)).isClosed)
  have hs : G.source e = p := (G.mem_halfEdges p (e, true)).1 (by simp [hp])
  have hend : ∀ e', ∀ t ∈ Icc (0 : ℝ) 1, G.edge e' t = G.vertex p → e' = e ∧ t = 0 := by
    intro e' t ht h
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [G.edge_zero] at h
      have := (G.mem_halfEdges p (e', true)).2 (G.vertex_injective h)
      rw [hp, List.mem_singleton, Prod.mk.injEq] at this
      exact ⟨this.1, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [G.edge_one] at h
      have := (G.mem_halfEdges p (e', false)).2 (G.vertex_injective h)
      simp [hp] at this
    · exact absurd ⟨p, h.symm⟩ (G.edge_mem e' t ⟨h0, h1⟩).2
  refine ⟨_, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro (⟨w, hw, h⟩ | h | ⟨t, ⟨ht, ht'⟩, h⟩)
    · exact hw (G.vertex_injective h)
    · obtain ⟨e', t, ht, h⟩ := mem_iUnion.1 h
      exact e'.2 (hend _ t ht h).1
    · exact ht₀.not_ge ((hend _ t ht h).2 ▸ ht')
  · rintro x ⟨⟨w, rfl⟩ | hx, hn⟩
    · by_cases hw : w = p
      · exact ⟨0, ⟨le_rfl, ht₀.le⟩, by rw [G.edge_zero, hs, hw]⟩
      · exact absurd (.inl ⟨w, hw, rfl⟩) hn
    · obtain ⟨e', t, ht, rfl⟩ := mem_iUnion.1 hx
      by_cases he : e' = e
      · subst he
        exact ⟨t, ⟨ht.1, le_of_not_ge fun h => hn (.inr (.inr ⟨t, ⟨ht, h⟩, rfl⟩))⟩, rfl⟩
      · exact absurd (.inr (.inl (mem_iUnion.2 ⟨⟨e', he⟩, t, ht, rfl⟩))) hn

variable [Preadditive C] {A : Type a} [Finite A] {P : Set S} {v : A → ℝ → S} {V : A → C}

/-- **Short pieces of the edges from the marked points are cut off.** -/
theorem IsMarkedGraph.exists_cut {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph P v V G.toGraphData) (hP : P.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : ColouredGraph C σ Pᶜ) (K : Set S), IsClosed K ∧ K ⊆ ⋃ a, v a '' Icc 0 δ ∧
      G.AgreeOutside H.toGraphData K ∧ H.support ⊆ G.support := by
  classical
  have hnear : ∀ a, ∃ O ∈ 𝓝 (v a 0), G.support ∩ O ⊆ v a '' Icc 0 δ ∧
      ∀ b, v b 0 ∈ O → v b 0 = v a 0 := by
    intro a
    obtain ⟨p, e, hpv, hpe, -, -, ε, hε, ψ, h0, hm, hc, hI, hψ⟩ := hG.leg a
    have hε' : min ε δ ∈ Ioc 0 ε := ⟨lt_min hε.1 hδ, min_le_left _ _⟩
    have hsub : Icc 0 (min ε δ) ⊆ Icc 0 ε := Icc_subset_Icc_right hε'.2
    have ht₀ : 0 < ψ (min ε δ) := h0 ▸ hm ⟨le_rfl, hε.1.le⟩ ⟨hε'.1.le, hε'.2⟩ hε'.1
    obtain ⟨O, hO, hOG⟩ := exists_nhds_edge G hpe ht₀
    have hfin : {x | ∃ b, v b 0 = x ∧ x ≠ v a 0}.Finite :=
      (finite_range fun b => v b 0).subset fun x ⟨b, hb, _⟩ => ⟨b, hb⟩
    refine ⟨O ∩ {x | ∃ b, v b 0 = x ∧ x ≠ v a 0}ᶜ, Filter.inter_mem (hpv ▸ hO)
      (hfin.isClosed.isOpen_compl.mem_nhds fun ⟨_, _, h⟩ => h rfl), fun x hx => ?_,
      fun b hb => by_contra fun h => hb.2 ⟨b, rfl, h⟩⟩
    obtain ⟨t, ht, rfl⟩ := hOG ⟨hx.1, hx.2.1⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hε'.1.le (hc.mono hsub) (h0.symm ▸ ht)
    exact ⟨s, ⟨hs.1, hs.2.trans (min_le_right _ _)⟩, (hψ s (hsub hs)).symm⟩
  choose O hO hOG hOv using hnear
  have key : ∀ T : Finset A, ∃ (G' : ColouredGraph C σ univ) (K : Set S), IsClosed K ∧
      K ⊆ G.support ∩ ⋃ a ∈ T, O a ∧ G.AgreeOutside G'.toGraphData K ∧
      G'.support ⊆ G.support ∧ ∀ a ∈ T, v a 0 ∉ G'.support := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨G, ∅, isClosed_empty, empty_subset _, agreeOutside_self _ _, subset_rfl,
        by simp⟩
    | @insert a T _ ih =>
      obtain ⟨G₁, K₁, hK₁, hKO, hag, hsub, hoff⟩ := ih
      by_cases ha : v a 0 ∈ G₁.support
      · obtain ⟨p, e, hpv, hpe, -⟩ := hG.leg a
        have hpK : G.vertex p ∉ K₁ := fun h => by
          obtain ⟨b, hb, hbO⟩ := mem_iUnion₂.1 (hKO h).2
          exact hoff b hb (hOv b a (hpv ▸ hbO) ▸ ha)
        obtain ⟨p', hp', he, -⟩ := hag.1.2 p hpK
        obtain ⟨a', ha'⟩ : ∃ a', G₁.halfEdges p' = [a'] := by
          refine List.length_eq_one_iff.1 ?_
          simpa [GraphData.ends, hpe] using (congrArg List.length he).symm
        obtain ⟨G₂, K₂, hK₂, hKO₂, hag₂, hsub₂, hoff₂⟩ := exists_cutEnd G₁ ha' (O := O a)
          (by rw [hp', hpv]; exact hO a)
        refine ⟨G₂, K₁ ∪ K₂, hK₁.union hK₂, union_subset (hKO.trans ?_) (hKO₂.trans ?_),
          AgreeOutside.trans (agreeOutside_mono subset_union_left hag)
            (agreeOutside_mono subset_union_right hag₂), hsub₂.trans hsub, fun b hb => ?_⟩
        · exact inter_subset_inter_right _ (biUnion_subset_biUnion_left (Finset.subset_insert a T))
        · exact inter_subset_inter hsub
            (subset_biUnion_of_mem (u := O) (Finset.mem_insert_self a T))
        · rcases Finset.mem_insert.1 hb with rfl | hb
          · rwa [hp', hpv] at hoff₂
          · exact fun h => hoff b hb (hsub₂ h)
      · refine ⟨G₁, K₁, hK₁, hKO.trans (inter_subset_inter_right _
          (biUnion_subset_biUnion_left (Finset.subset_insert a T))), hag, hsub, fun b hb => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ha
        · exact hoff b hb
  have := Fintype.ofFinite A
  obtain ⟨G', K, hK, hKO, hag, hsub, hoff⟩ := key Finset.univ
  obtain ⟨H, hH⟩ := exists_graph_compl G' hP (disjoint_left.2 fun x hx hxP => by
    obtain ⟨a, rfl⟩ := hG.mem_range x hxP (hsub hx)
    exact hoff a (Finset.mem_univ a) hx)
  refine ⟨H, K, hK, fun x hx => ?_, hH ▸ hag, hH ▸ hsub⟩
  obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 (hKO hx).2
  exact mem_iUnion.2 ⟨a, hOG a ⟨(hKO hx).1, ha⟩⟩

end BordismPresentation.StringNets
