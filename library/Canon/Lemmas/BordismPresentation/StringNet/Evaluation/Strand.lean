import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Unique

/-!
# Strands

A path on a graph that meets no vertex runs along one edge.  So a piece in which a graph without
vertices has the points of a vertex with two legs, and which it leaves in the same legs, holds one
strand, whose value is the coevaluation.

## Main results

* `BordismPresentation.StringNets.exists_edge_path`: paths off the vertices.
* `BordismPresentation.StringNets.hasValue_of_isStar_pair`: the value of the strand.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- A decreasing function and an increasing one that begins where the first ends have a common
value after the beginning. -/
theorem exists_common_value {θ ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hθ : ContinuousOn θ (Icc 0 1))
    (hθa : StrictAntiOn θ (Icc 0 1)) (hψ : ContinuousOn ψ (Icc a b))
    (hψm : StrictMonoOn ψ (Icc a b)) (h : ψ a = θ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ r ∈ Ioo a b, ψ r = θ t := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlt : θ 1 < ψ b := h ▸ hψm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), θ t < ψ b ∧ t ∈ Ico (0 : ℝ) 1 := by
    have h2 : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT one_pos
    refine .and ?_ h2
    exact ((hθ 1 h1).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset h2 Ico_subset_Icc_self))).eventually (eventually_lt_nhds hlt)
  obtain ⟨t, htb, ht⟩ := hev.exists
  have hta : ψ a < θ t := h ▸ hθa (Ico_subset_Icc_self ht) h1 ht.2
  obtain ⟨r, hr, hrt⟩ := intermediate_value_Ioo hab.le hψ ⟨hta, htb⟩
  exact ⟨t, Ico_subset_Icc_self ht, r, hr, hrt⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' U₀ : Set S} {h : ℂ → S}
  {Q : Set ℂ}

/-- **A path on the graph off the vertices runs along one edge**, forwards or backwards. -/
theorem exists_edge_path (G : ColouredGraph C σ U) {P : ℝ → S} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn P (Icc a b)) (hi : InjOn P (Icc a b))
    (hP : ∀ t ∈ Icc a b, P t ∈ G.support ∧ P t ∉ range G.vertex) :
    ∃ e θ, ContinuousOn θ (Icc a b) ∧ MapsTo θ (Icc a b) (Ioo 0 1) ∧
      (∀ t ∈ Icc a b, G.edge e (θ t) = P t) ∧
        (StrictMonoOn θ (Icc a b) ∨ StrictAntiOn θ (Icc a b)) := by
  have hex : ∀ t ∈ Icc a b, ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = P t := by
    intro t ht
    obtain ⟨hs, hv⟩ := hP t ht
    obtain ⟨e, τ, hτ, he⟩ := mem_iUnion.1 (hs.resolve_left hv)
    exact ⟨e, τ, mem_Ioo_of_edge_eq G hτ he fun v hv' => hv ⟨v, hv'⟩, he⟩
  obtain ⟨e, τ₀, hτ₀, he₀⟩ := hex a (left_mem_Icc.2 hab)
  have hclosed : ∀ (e' : Fin G.numEdges) (F : Set ℝ), IsClosed F →
      IsClosed (G.edge e' '' (Icc 0 1 ∩ F)) := fun e' F hF =>
    ((isCompact_Icc.inter_right hF).image_of_continuousOn
      ((continuousOn_graph_edge G e').mono inter_subset_left)).isClosed
  have hclosed' : ∀ e' : Fin G.numEdges, IsClosed (G.edge e' '' Icc 0 1) := fun e' => by
    simpa using hclosed e' univ isClosed_univ
  -- all points are on the edge of the first one
  have hall : ∀ t ∈ Icc a b, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = P t := by
    by_contra! hne
    obtain ⟨t, ht, hne⟩ := hne
    obtain ⟨e₁, τ₁, hτ₁, he₁⟩ := hex t ht
    have hne₁ : e₁ ≠ e := by
      rintro rfl
      exact hne τ₁ hτ₁ he₁
    obtain ⟨x, ⟨r, hr, rfl⟩, ⟨τ, hτ, hx⟩, hx'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image P hc) (G.edge e '' Icc 0 1)
      (⋃ e' ∈ {e' : Fin G.numEdges | e' ≠ e}, G.edge e' '' Icc 0 1) (hclosed' e)
      ((toFinite _).isClosed_biUnion fun e' _ => hclosed' e')
      (by
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨e', τ, hτ, he'⟩ := hex r hr
        by_cases hee : e' = e
        · exact .inl ⟨τ, Ioo_subset_Icc_self hτ, hee ▸ he'⟩
        · exact .inr (mem_biUnion (x := e') hee ⟨τ, Ioo_subset_Icc_self hτ, he'⟩))
      ⟨P a, mem_image_of_mem P (left_mem_Icc.2 hab), τ₀, Ioo_subset_Icc_self hτ₀, he₀⟩
      ⟨P t, mem_image_of_mem P ht, mem_biUnion (x := e₁) hne₁
        ⟨τ₁, Ioo_subset_Icc_self hτ₁, he₁⟩⟩
    obtain ⟨e', he', τ', hτ', hx'⟩ := mem_iUnion₂.1 hx'
    exact he' (eq_of_edge_eq G (mem_Ioo_of_edge_eq G hτ hx fun v hv => (hP r hr).2 ⟨v, hv⟩) hτ'
      (hx.trans hx'.symm)).1
  choose! θ hθI hθ using hall
  have hcont : ContinuousOn θ (Icc a b) := by
    refine continuousOn_iff_isClosed.2 fun F hF => ?_
    obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hc _ (hclosed e F hF)
    refine ⟨u, hu, ?_⟩
    rw [← hue]
    ext t
    refine and_congr_left fun ht => ⟨fun hF' => ⟨θ t, ⟨Ioo_subset_Icc_self (hθI t ht), hF'⟩,
      hθ t ht⟩, fun ⟨r, hr, hrt⟩ => ?_⟩
    rw [mem_preimage, ← (eq_of_edge_eq G (hθI t ht) hr.1 ((hθ t ht).trans hrt.symm)).2]
    exact hr.2
  refine ⟨e, θ, hcont, hθI, hθ, hcont.strictMonoOn_of_injOn_Icc' hab fun t ht r hr htr => ?_⟩
  exact hi ht hr ((hθ t ht).symm.trans ((congrArg (G.edge e) htr).trans (hθ r hr)))

/-- A stretch of an edge outside a set is traced with its ends in a graph that agrees there. -/
theorem isTraced_of_outside (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {K : Set S}
    (ha : G.toGraphData.AgreeOutside G'.toGraphData K) {e : Fin G.numEdges} {a b : ℝ} (h0 : 0 ≤ a)
    (h1 : b ≤ 1) (hab : a < b) (hK : ∀ t ∈ Ioo a b, G.edge e t ∉ K) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  refine isTraced_of_interior G G' h0 h1 hab (fun t ht ⟨v, hv⟩ => ?_) fun s u has hsu hub => ?_
  · obtain ⟨w, hw, -⟩ := ha.2.2 v (hv ▸ hK t ht)
    exact (G.edge_mem e t ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩).2 ⟨w, hw.trans hv⟩
  · exact ha.1.1 e s ⟨(h0.trans_lt has).le, ((hsu.trans hub).trans_le h1).le⟩ u
      ⟨(h0.trans_lt (has.trans hsu)).le, (hub.trans_le h1).le⟩ hsu fun t ht =>
        hK t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩

/-- **An edge that comes along a path in a piece to a leg** of a graph that agrees outside the piece
has the colour and the direction of the leg. -/
theorem colour_eq_of_path_to_leg (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' Q)) {x : Leg C}
    (hx : IsLegAt G.toGraphData h Q x) {e' : Fin G'.numEdges} {θ : ℝ → ℝ}
    (hc : ContinuousOn θ (Icc 0 1)) (hI : MapsTo θ (Icc 0 1) (Ioo 0 1))
    (hθ : StrictMonoOn θ (Icc 0 1) ∨ StrictAntiOn θ (Icc 0 1))
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, G'.edge e' (θ t) ∈ h '' Q) (h1 : G'.edge e' (θ 1) = h x.point) :
    G'.colour e' = x.colour.1 ∧ (x.colour.2 = true → StrictMonoOn θ (Icc 0 1)) ∧
      (x.colour.2 = false → StrictAntiOn θ (Icc 0 1)) := by
  obtain ⟨e, τ, hτ, he, hcol, hev⟩ := hx
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  cases hs : x.colour.2 with
  | true =>
    simp only [hs, iff_true] at hev
    obtain ⟨u, hu, hout⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hτ.2).1
      ((hev.filter_mono (nhdsGT_le_nhdsNE τ)).and (Ioo_mem_nhdsGT hτ.2))
    have hu' : τ < min u 1 := lt_min hu hτ.2
    have hK : ∀ t ∈ Ioo τ (min u 1), G.edge e t ∉ h '' Q := fun t ht hmem =>
      ht.1.not_gt ((hout ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1.1 hmem)
    obtain ⟨e'', ψ, hcol', hm, hψ, hψI, hψe⟩ :=
      isTraced_of_outside G G' ha hτ.1.le (min_le_right u 1) hu' hK
    obtain ⟨rfl, hψτ⟩ := eq_of_edge_eq G' (hI h1I) (hψI (left_mem_Icc.2 hu'.le))
      (h1.trans (he.symm.trans (hψe τ (left_mem_Icc.2 hu'.le)).symm))
    refine ⟨hcol'.trans hcol, fun _ => hθ.resolve_right fun hanti => ?_, by simp⟩
    obtain ⟨t, ht, r, hr, hrt⟩ := exists_common_value hu' hc hanti hψ hm hψτ
    exact hK r hr (hψe r (Ioo_subset_Icc_self hr) ▸ hrt ▸ hQ t ht)
  | false =>
    simp only [hs, Bool.false_eq_true, iff_false] at hev
    obtain ⟨u, hu, hout⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτ.1).1
      ((hev.filter_mono (nhdsLT_le_nhdsNE τ)).and (Ioo_mem_nhdsLT hτ.1))
    have hu' : max u 0 < τ := max_lt hu hτ.1
    have hK : ∀ t ∈ Ioo (max u 0) τ, G.edge e t ∉ h '' Q := fun t ht hmem =>
      (hout ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩).1.1 hmem ht.2
    obtain ⟨e'', ψ, hcol', hm, hψ, hψI, hψe⟩ :=
      isTraced_of_outside G G' ha (le_max_right u 0) hτ.2.le hu' hK
    obtain ⟨rfl, hψτ⟩ := eq_of_edge_eq G' (hI h1I) (hψI (right_mem_Icc.2 hu'.le))
      (h1.trans (he.symm.trans (hψe τ (right_mem_Icc.2 hu'.le)).symm))
    refine ⟨hcol'.trans hcol, by simp, fun _ => hθ.resolve_left fun hmono => ?_⟩
    have hneg : ∀ r ∈ Icc (-τ) (-max u 0), -r ∈ Icc (max u 0) τ := fun r hr =>
      ⟨le_neg_of_le_neg hr.2, neg_le.1 hr.1⟩
    obtain ⟨t, ht, r, hr, hrt⟩ := exists_common_value (θ := fun t => -θ t) (ψ := fun r => -ψ (-r))
      (neg_lt_neg hu') hc.neg (fun a ha b hb hab => neg_lt_neg (hmono ha hb hab))
      (hψ.comp continuous_neg.continuousOn hneg).neg
      (fun a ha b hb hab => neg_lt_neg (hm (hneg b hb) (hneg a ha) (neg_lt_neg hab)))
      (by simp [hψτ])
    have hr' : -r ∈ Ioo (max u 0) τ := ⟨lt_neg_of_lt_neg hr.2, neg_lt.1 hr.1⟩
    exact hK _ hr' (hψe _ (Ioo_subset_Icc_self hr') ▸ neg_inj.1 hrt ▸ hQ t ht)

/-- A straight line in a piece to a frontier point runs along one edge when its points are on the
graph and no vertices. -/
theorem exists_edge_segment (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q)
    {m z : ℂ} (hm : m ∈ interior Q) (hz : z ∈ frontier Q) (hs : h '' segment ℝ m z ⊆ G.support)
    (hv : ∀ v, G.vertex v ∉ h '' Q) :
    ∃ e θ, ContinuousOn θ (Icc 0 1) ∧ MapsTo θ (Icc 0 1) (Ioo 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G.edge e (θ t) = h ((1 - t : ℝ) * m + (t : ℝ) * z)) ∧
        (StrictMonoOn θ (Icc 0 1) ∨ StrictAntiOn θ (Icc 0 1)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) * m + (t : ℝ) * z : ℂ) ∈ Q := fun t ht =>
    combination_mem hQ.convex (interior_subset hm) (hQ.frontier_subset hz) ht
  refine exists_edge_path G zero_le_one ?_ (fun t ht r hr htr => ?_) fun t ht =>
    ⟨hs ⟨_, ?_, rfl⟩, ?_⟩
  · exact (continuousOn_disc hd).comp (by fun_prop) fun t ht => hQ.subset (hmem t ht)
  · have := hd.injOn (hQ.subset (hmem t ht)) (hQ.subset (hmem r hr)) htr
    have hzm : z - m ≠ 0 := sub_ne_zero.2 fun e => hz.2 (e ▸ hm)
    have h2 : ((t : ℂ) - r) * (z - m) = 0 := by
      push_cast at this
      linear_combination this
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hzm)
  · exact ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, by simp⟩
  · rintro ⟨v, hv'⟩
    exact hv v ⟨_, hmem t ht, hv'.symm⟩

/-- **The value of a strand**: a graph without vertices in the piece, with the points of a vertex
with two legs there and the same part outside, has the coevaluation as value. -/
theorem hasValue_of_isStar_pair [PivotalCategoryB C] (G : ColouredGraph C σ U)
    (G' : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' Q)) {X : C} {v : Fin G.numVertices}
    {m y z : ℂ} (he : G.ends v = [(X, true), (X, false)])
    (hs : G.toGraphData.IsStar h Q v m [y, z]) (hv : ∀ v, G'.vertex v ∉ h '' Q)
    (hsup : G'.support ∩ h '' Q = G.support ∩ h '' Q) :
    HasValue G'.toGraphData h Q [⟨y, (X, true)⟩, ⟨z, (X, false)⟩] (turnOn (X, true)) := by
  have H : HasLegs G.toGraphData h Q [⟨y, (X, true)⟩, ⟨z, (X, false)⟩] :=
    hasLegs_of_isStar G hd hQ he hs
  have hunion : G'.support ∩ h '' Q = h '' (segment ℝ z m ∪ segment ℝ m y) := by
    rw [hsup, support_inter_of_isStar hQ hs (by simp), segment_symm ℝ z m, union_comm]
    simp
  have hy := H.mem_frontier ⟨y, (X, true)⟩ (by simp)
  have hz := H.mem_frontier ⟨z, (X, false)⟩ (by simp)
  have hsy : h '' segment ℝ m y ⊆ G'.support := fun x hx =>
    (hunion.ge (image_mono subset_union_right hx)).1
  have hsz : h '' segment ℝ m z ⊆ G'.support := fun x hx =>
    (hunion.ge (image_mono subset_union_left (segment_symm ℝ m z ▸ hx))).1
  obtain ⟨e₁, θ₁, hc₁, hI₁, he₁, hθ₁⟩ := exists_edge_segment G' hd hQ hs.1 hy hsy hv
  obtain ⟨e₂, θ₂, hc₂, hI₂, he₂, hθ₂⟩ := exists_edge_segment G' hd hQ hs.1 hz hsz hv
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 : G'.edge e₁ (θ₁ 0) = G'.edge e₂ (θ₂ 0) := by simp [he₁ 0 h0I, he₂ 0 h0I]
  obtain ⟨rfl, hj⟩ := eq_of_edge_eq G' (hI₁ h0I) (Ioo_subset_Icc_self (hI₂ h0I)) h0
  have hmem : ∀ {x : ℂ}, x ∈ frontier Q → ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t : ℝ) * m + (t : ℝ) * x : ℂ) ∈ Q := fun hx t ht =>
    combination_mem hQ.convex (interior_subset hs.1) (hQ.frontier_subset hx) ht
  obtain ⟨rfl, hm₁, -⟩ := colour_eq_of_path_to_leg G G' ha (H.isLegAt ⟨y, (X, true)⟩ (by simp)) hc₁
    hI₁ hθ₁ (fun t ht => he₁ t ht ▸ mem_image_of_mem h (hmem hy t ht))
    (by simp [he₁ 1 (right_mem_Icc.2 zero_le_one)])
  obtain ⟨-, -, hm₂⟩ := colour_eq_of_path_to_leg G G' ha
    (H.isLegAt ⟨z, (G'.colour e₂, false)⟩ (by simp)) hc₂
    hI₂ hθ₂ (fun t ht => he₂ t ht ▸ mem_image_of_mem h (hmem hz t ht))
    (by simp [he₂ 1 (right_mem_Icc.2 zero_le_one)])
  have hflip : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  refine .strand e₂ z m y (fun t => θ₂ (1 - t)) θ₁ hs.1 hz hy (by simp [hj])
    (fun a ha b hb hab => hm₂ rfl (hflip hb) (hflip ha) (sub_lt_sub_left hab 1))
    (hc₂.comp (by fun_prop) hflip) (fun t ht => Ioo_subset_Icc_self (hI₂ (hflip ht)))
    (hm₁ rfl) hc₁ (fun t ht => Ioo_subset_Icc_self (hI₁ ht)) (fun t ht => ⟨?_, he₁ t ht⟩) hunion.le
    (disjoint_left.2 fun x ⟨w, hw⟩ hx => hv w (hw ▸ hx))
  rw [he₂ _ (hflip ht)]
  congr 1
  push_cast
  ring

end BordismPresentation.StringNets
