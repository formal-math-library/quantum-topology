import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Shrink
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Frame

/-!
# Graphs that agree outside a disc and are radial near its sides

Two graphs that agree outside a disc and near its sides consist of the same radial stretches at
the same legs agree outside the inner square.

## Main definitions

* `BordismPresentation.StringNets.IsRadial`: radial near the sides.

## Main results

* `BordismPresentation.StringNets.agreeOutside_innerSquare`: they agree outside the inner square.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- Within `η` of the sides the graph consists of the segments from the legs towards the centre,
without a vertex. -/
structure IsRadial (G : GraphData C S) (h : ℂ → S) (L : List (Leg C)) (η : ℝ) : Prop where
  vertex : ∀ v, ∀ y ∈ unitSquare, G.vertex v = h y → η ≤ rimDist y
  segment : ∀ y ∈ unitSquare, rimDist y < η → h y ∈ G.support →
    ∃ x ∈ L, y ∈ segment ℝ x.point squareCentre
  support : ∀ x ∈ L, ∀ y ∈ _root_.segment ℝ x.point squareCentre, rimDist y < η →
    h y ∈ G.support

theorem IsRadial.mono {G : GraphData C S} {h : ℂ → S} {L : List (Leg C)} {η η' : ℝ}
    (hG : IsRadial G h L η) (hη : η' ≤ η) : IsRadial G h L η' :=
  ⟨fun v y hy hv => hη.trans (hG.vertex v y hy hv),
    fun y hy hyη => hG.segment y hy (hyη.trans_le hη),
    fun x hx y hy hyη => hG.support x hx y hy (hyη.trans_le hη)⟩

theorem mem_innerSquare_iff {y : ℂ} {η : ℝ} (hη : 0 < η) :
    y ∈ innerSquare η ↔ η ≤ rimDist y := by
  refine ⟨fun h => le_rimDist_of_mem ⟨h.1, h.2⟩, fun h => ?_⟩
  obtain ⟨a, b, c, d⟩ := rimDist_le_of_pos (rimDist_pos_iff.1 (hη.trans_le h))
  exact ⟨⟨h.trans a, by linarith [h.trans b]⟩, h.trans c, by linarith [h.trans d]⟩

/-- Along the segment from a point of the sides to the centre the distance to the sides is half
the time. -/
theorem rimDist_segment {w : ℂ} (hw : w ∈ unitSquare) (hw' : w ∉ openUnitSquare) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : rimDist (w + t • (squareCentre - w)) = t / 2 := by
  refine le_antisymm (max_le (by linarith [ht.1]) ?_) (half_mul_le_rimDist hw ht)
  obtain ⟨⟨a, b⟩, c, d⟩ := hw
  simp only [openUnitSquare, Complex.mem_reProdIm, mem_Ioo, not_and, not_lt, and_imp] at hw'
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul, squareCentre, min_le_iff]
  rcases a.eq_or_lt with h0 | h0
  · exact .inl (.inl (by rw [← h0]; linarith))
  rcases b.eq_or_lt with h1 | h1
  · exact .inl (.inr (by rw [h1]; linarith))
  rcases c.eq_or_lt with h2 | h2
  · exact .inr (.inl (by rw [← h2]; linarith))
  exact .inr (.inr (by rw [le_antisymm d (hw' h0 h1 h2)]; linarith))

theorem isCompact_innerSquare (η : ℝ) : IsCompact (innerSquare η) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A part of a traced interval is traced. -/
theorem IsTraced.mono {G G' : GraphData C S} {e : Fin G.numEdges} {a b c d : ℝ}
    (hf : IsTraced G G' e a b) (hac : a ≤ c) (hdb : d ≤ b) : IsTraced G G' e c d := by
  obtain ⟨e', ψ, hc, hm, hk, hI, he⟩ := hf
  exact ⟨e', ψ, hc, hm.mono (Icc_subset_Icc hac hdb), hk.mono (Icc_subset_Icc hac hdb),
    hI.mono_left (Icc_subset_Icc hac hdb), fun t ht => he t (Icc_subset_Icc hac hdb ht)⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

variable [T2Space S]

/-- A path in the graph that misses the vertices runs in one open edge, with continuous time. -/
theorem exists_edge_time (G : ColouredGraph C σ U) {γ : ℝ → S} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b))
    (hsub : ∀ t ∈ Icc a b, γ t ∈ G.support ∧ γ t ∉ range G.vertex) :
    ∃ (e : Fin G.numEdges) (ψ : ℝ → ℝ), ContinuousOn ψ (Icc a b) ∧
      ∀ t ∈ Icc a b, ψ t ∈ Ioo (0 : ℝ) 1 ∧ G.edge e (ψ t) = γ t := by
  classical
  have hedge : ∀ t ∈ Icc a b, ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.edge e τ = γ t := by
    intro t ht
    obtain ⟨hv | hs, hnv⟩ := hsub t ht
    · exact absurd hv hnv
    obtain ⟨e, τ, hτ, hτe⟩ := mem_iUnion.1 hs
    refine ⟨e, τ, ⟨hτ.1.lt_of_ne' fun h0 => hnv ?_, hτ.2.lt_of_ne fun h0 => hnv ?_⟩, hτe⟩
    · exact ⟨G.source e, by rw [← G.edge_zero, ← h0, hτe]⟩
    · exact ⟨G.target e, by rw [← G.edge_one, ← h0, hτe]⟩
  let Cset : Fin G.numEdges → Set ℝ := fun e => Icc a b ∩ γ ⁻¹' (G.edge e '' Icc 0 1)
  have hcl : ∀ e, IsClosed (Cset e) := fun e => hγ.preimage_isClosed_of_isClosed isClosed_Icc
    (isCompact_Icc.image_of_continuousOn (continuousOn_graph_edge G e)).isClosed
  obtain ⟨e, τ₀, hτ₀, hτ₀e⟩ := hedge a (left_mem_Icc.2 hab)
  have huniq : ∀ e', ∀ t ∈ Cset e', ∀ e'', ∀ τ ∈ Ioo (0 : ℝ) 1, G.edge e'' τ = γ t → e'' = e' :=
    fun e' t ⟨_, τ', hτ', he'⟩ e'' τ hτ he'' =>
      ((eq_of_edge_eq G hτ hτ' (he''.trans he'.symm)).1).symm
  have hall : Icc a b ⊆ Cset e := by
    intro t ht
    by_contra hn
    obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (Cset e)
      (⋃ e' ∈ {e' | e' ≠ e}, Cset e') (hcl e)
      ((toFinite _).isClosed_biUnion fun e' _ => hcl e') (fun x hx => by
        obtain ⟨e', τ, hτ, he'⟩ := hedge x hx
        by_cases hee : e' = e
        · exact Or.inl ⟨hx, τ, Ioo_subset_Icc_self hτ, hee ▸ he'⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨e', hee, hx, τ, Ioo_subset_Icc_self hτ, he'⟩))
      ⟨a, left_mem_Icc.2 hab, left_mem_Icc.2 hab, τ₀, Ioo_subset_Icc_self hτ₀, hτ₀e⟩
      (by
        obtain ⟨e', τ, hτ, he'⟩ := hedge t ht
        exact ⟨t, ht, mem_iUnion₂.2 ⟨e', fun hee => hn ⟨ht, τ, Ioo_subset_Icc_self hτ, hee ▸ he'⟩,
          ht, τ, Ioo_subset_Icc_self hτ, he'⟩⟩)
    obtain ⟨e', hne, hx2⟩ := mem_iUnion₂.1 hx2
    obtain ⟨e'', τ, hτ, he''⟩ := hedge x hx1.1
    exact hne ((huniq e' x hx2 e'' τ hτ he'').symm.trans (huniq e x hx1 e'' τ hτ he''))
  -- the times stay away from the ends
  let T : Set ℝ := Icc 0 1 ∩ G.edge e ⁻¹' (γ '' Icc a b)
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    ((continuousOn_graph_edge G e).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn hγ).isClosed) inter_subset_left
  have hTI : T ⊆ Ioo 0 1 := by
    rintro τ ⟨hτ, t, ht, hte⟩
    refine ⟨hτ.1.lt_of_ne' fun h0 => (hsub t ht).2 ?_, hτ.2.lt_of_ne fun h0 => (hsub t ht).2 ?_⟩
    · exact ⟨G.source e, by rw [hte, h0, G.edge_zero]⟩
    · exact ⟨G.target e, by rw [hte, h0, G.edge_one]⟩
  have hmap : MapsTo γ (Icc a b) (G.edge e '' T) := fun t ht => by
    obtain ⟨-, τ, hτ, he'⟩ := hall ht
    exact ⟨τ, ⟨hτ, t, ht, he'.symm⟩, he'⟩
  refine ⟨e, invFunOn (G.edge e) T ∘ γ, (continuousOn_invFunOn_of_isCompact hT
    ((continuousOn_graph_edge G e).mono inter_subset_left) ((G.edge_injOn e).mono hTI)).comp hγ
        hmap,
    fun t ht => ⟨hTI (invFunOn_mem (hmap ht)), invFunOn_eq (hmap ht)⟩⟩

/-- A point of the graph off the inner square is a point of the other graph, and not a vertex of
it unless it is one of the graph. -/
theorem mem_support_of_radial (G G' : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} {η : ℝ} (hη : 0 < η) (hG : IsRadial G.toGraphData h L η)
    (hG' : IsRadial G'.toGraphData h L η)
    (ha : G.toGraphData.OccursOutside G'.toGraphData (h '' unitSquare)) {p : S}
    (hp : p ∈ G.support) (hpQ : p ∉ h '' innerSquare η) : p ∈ G'.support := by
  by_cases hq : p ∈ h '' unitSquare
  · obtain ⟨y, hy, rfl⟩ := hq
    have hyη : rimDist y < η := not_le.1 fun hle =>
      hpQ (mem_image_of_mem h ((mem_innerSquare_iff hη).2 hle))
    obtain ⟨x, hx, hseg⟩ := hG.segment y hy hyη hp
    exact hG'.support x hx y hseg hyη
  rcases hp with ⟨v, rfl⟩ | hp
  · obtain ⟨v', hv', -⟩ := ha.2 v hq
    exact Or.inl ⟨v', hv'⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hp
    -- a short piece of the edge outside the disc
    have hev : ∀ᶠ t' in 𝓝[Icc 0 1] t, G.edge e t' ∉ h '' unitSquare :=
      (continuousOn_graph_edge G e t ht).eventually
        ((isCompact_unitSquare.image_of_continuousOn
          (continuousOn_disc hd)).isClosed.isOpen_compl.mem_nhds hq)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hsub : ∀ t' ∈ Icc (max 0 (t - δ / 2)) (min 1 (t + δ / 2)), G.edge e t' ∉ h '' unitSquare :=
      fun t' ht' => hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right 0 (t - δ / 2), min_le_right 1 (t + δ / 2), ht'.1,
          ht'.2], (le_max_left _ _).trans ht'.1, ht'.2.trans (min_le_left _ _)⟩
    have htI : t ∈ Icc (max 0 (t - δ / 2)) (min 1 (t + δ / 2)) :=
      ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    obtain ⟨e', ψ, -, -, -, hI, he⟩ := ha.1 e (max 0 (t - δ / 2))
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩ (min 1 (t + δ / 2))
      ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
      (max_lt (lt_min one_pos (by linarith [ht.1]))
        (lt_min (by linarith [ht.2]) (by linarith))) hsub
    exact Or.inr (mem_iUnion.2 ⟨e', ψ t, hI htI, he t htI⟩)

/-- An edge on an interval of inner times off the inner square is followed. -/
theorem isTraced_of_radial (G G' : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L) {η : ℝ} (hη : 0 < η)
    (hG : IsRadial G.toGraphData h L η) (hG' : IsRadial G'.toGraphData h L η)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' unitSquare)) {e : Fin G.numEdges}
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Ioo 0 1)
    (hout : ∀ t ∈ Icc a b, G.edge e t ∉ h '' innerSquare η) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  have hsq : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  -- the interval is enlarged until the edge leaves the disc in it
  obtain ⟨a₁, b₁, ha₁, hb₁, hI₁, hout₁, t₀, ht₀, hq₀⟩ : ∃ a₁ b₁, a₁ ≤ a ∧ b ≤ b₁ ∧
      Icc a₁ b₁ ⊆ Ioo 0 1 ∧ (∀ t ∈ Icc a₁ b₁, G.edge e t ∉ h '' innerSquare η) ∧
      ∃ t₀ ∈ Icc a₁ b₁, G.edge e t₀ ∉ h '' unitSquare := by
    by_cases hsome : ∃ t₀ ∈ Icc a b, G.edge e t₀ ∉ h '' unitSquare
    · exact ⟨a, b, le_rfl, le_rfl, hI, hout, hsome⟩
    push Not at hsome
    obtain ⟨y, hy, hye⟩ := hsome a (left_mem_Icc.2 hab.le)
    have hyη : rimDist y < η := not_le.1 fun hle =>
      hout a (left_mem_Icc.2 hab.le) (hye ▸ mem_image_of_mem h ((mem_innerSquare_iff hη).2 hle))
    obtain ⟨x, hx, hseg⟩ := hG.segment y hy hyη
      (hye ▸ Or.inr (mem_iUnion.2 ⟨e, a, Ioo_subset_Icc_self (hI (left_mem_Icc.2 hab.le)), rfl⟩))
    obtain ⟨e₁, τ, hτ, he₁, -⟩ := H.isLegAt x hx
    have hzf := H.mem_frontier x hx
    rw [segment_eq_image'] at hseg
    obtain ⟨r, hr, rfl⟩ := hseg
    -- the segment up to the point lies in the edge
    have hmono : ∀ t ∈ Icc (0 : ℝ) 1, x.point + t • (r • (squareCentre - x.point)) ∈ unitSquare ∧
        rimDist (x.point + t • (r • (squareCentre - x.point))) < η := by
      intro t ht
      have hxs := (mem_of_mem_frontier_unitSquare hzf).1
      rw [smul_smul]
      refine ⟨?_, ?_⟩
      · exact isPiece_unitSquare.convex.add_smul_sub_mem hxs (openUnitSquare_subset
          (interior_unitSquare ▸ squareCentre_mem_interior))
          ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩
      · refine lt_of_le_of_lt ?_ hyη
        have hx' := (mem_of_mem_frontier_unitSquare hzf).2
        rw [rimDist_segment hxs hx' ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩,
          rimDist_segment hxs hx' hr]
        linarith [mul_le_of_le_one_left hr.1 ht.2]
    obtain ⟨e₂, ψ, hψ, hψe⟩ := exists_edge_time G zero_le_one
      (γ := fun t => h (x.point + t • (r • (squareCentre - x.point))))
      ((continuousOn_disc hd).comp (by fun_prop) fun t ht => (hmono t ht).1) fun t ht =>
        ⟨hG.support x hx _ (by
            rw [segment_eq_image', smul_smul]
            exact ⟨t * r, ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩, rfl⟩) (hmono t ht).2,
          fun ⟨v, hv⟩ => (hG.vertex v _ (hmono t ht).1 hv).not_gt (hmono t ht).2⟩
    obtain ⟨rfl, h1⟩ := eq_of_edge_eq G (hψe 1 (right_mem_Icc.2 zero_le_one)).1
      (Ioo_subset_Icc_self (hI (left_mem_Icc.2 hab.le)))
      (by rw [(hψe 1 (right_mem_Icc.2 zero_le_one)).2, one_smul]; exact hye)
    obtain ⟨rfl, h0⟩ := eq_of_edge_eq G (hψe 0 (left_mem_Icc.2 zero_le_one)).1
      (Ioo_subset_Icc_self hτ)
      (by rw [(hψe 0 (left_mem_Icc.2 zero_le_one)).2, zero_smul, add_zero]; exact he₁.symm)
    have hbetween : ∀ t ∈ uIcc τ a, G.edge e₁ t ∉ h '' innerSquare η := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := (intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
        (by rwa [uIcc_of_le zero_le_one])) (show t ∈ uIcc (ψ 0) (ψ 1) by rwa [← h0, ← h1])
      rw [uIcc_of_le zero_le_one] at hu
      rw [(hψe u hu).2]
      rintro ⟨w, hw, hwe⟩
      obtain rfl := hd.injOn (innerSquare_subset hη.le hw) (hmono u hu).1 hwe
      exact ((mem_innerSquare_iff hη).1 hw).not_gt (hmono u hu).2
    -- just beyond the leg the edge is outside
    obtain ⟨d, ς, ε, hε, hς, hgerm⟩ :=
      (isTransverse_of_hasLegs G hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩ H).2.2
        e₁ τ hτ x.point hzf he₁
    have hτQ : G.edge e₁ τ ∉ h '' innerSquare η := hbetween τ left_mem_uIcc
    have hevτ : ∀ᶠ t in 𝓝 τ, t ∈ Ioo (0 : ℝ) 1 ∧ G.edge e₁ t ∉ h '' innerSquare η :=
      Eventually.and (isOpen_Ioo.eventually_mem hτ) (((continuousOn_graph_edge G e₁).continuousAt
        (Icc_mem_nhds hτ.1 hτ.2)).eventually (((isCompact_innerSquare η).image_of_continuousOn
          ((continuousOn_disc hd).mono (innerSquare_subset hη.le))).isClosed.isOpen_compl.mem_nhds
            hτQ))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hevτ
    obtain ⟨s, hs, hsδ⟩ : ∃ s, s ∈ Ioc (0 : ℝ) ε ∧ s < δ :=
      ⟨min ε (δ / 2), ⟨lt_min hε (half_pos hδ), min_le_left _ _⟩,
        (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
    let t₀ := τ - ς * s
    have hnear : ∀ t ∈ uIcc t₀ τ, t ∈ Ioo (0 : ℝ) 1 ∧ G.edge e₁ t ∉ h '' innerSquare η := by
      intro t ht
      refine hball ((Real.dist_le_of_mem_uIcc ht right_mem_uIcc).trans_lt ?_)
      rw [Real.dist_eq]
      rcases hς with rfl | rfl <;> simp [t₀, abs_of_pos hs.1, hsδ]
    have ha' := left_mem_Icc.2 hab.le
    refine ⟨min a t₀, max b t₀, min_le_left _ _, le_max_left _ _, ?_, ?_, t₀,
      ⟨min_le_right _ _, le_max_right _ _⟩, (hgerm s hs).2.2⟩
    · have hk := (hnear t₀ left_mem_uIcc).1
      exact fun t ht => ⟨(lt_min (hI ha').1 hk.1).trans_le ht.1,
        ht.2.trans_lt (max_lt (hI (right_mem_Icc.2 hab.le)).2 hk.2)⟩
    · intro t ht
      by_cases htab : t ∈ Icc a b
      · exact hout t htab
      have htu : t ∈ uIcc t₀ τ ∪ uIcc τ a := by
        refine uIcc_subset_uIcc_union_uIcc ?_
        rcases not_and_or.1 htab with hlt | hlt <;> rw [not_le] at hlt
        · exact mem_uIcc.2 (.inl ⟨(min_le_iff.1 ht.1).resolve_left hlt.not_ge, hlt.le⟩)
        · exact mem_uIcc.2 (.inr ⟨(hab.trans hlt).le, (le_max_iff.1 ht.2).resolve_left hlt.not_ge⟩)
      rcases htu with htu | htu
      exacts [(hnear t htu).2, hbetween t htu]
  -- on the larger interval
  have hsub : ∀ t ∈ Icc a₁ b₁, G.edge e t ∈ G'.support ∧ G.edge e t ∉ range G'.vertex := by
    intro t ht
    refine ⟨mem_support_of_radial G G' hd hη hG hG' ha.1
      (Or.inr (mem_iUnion.2 ⟨e, t, Ioo_subset_Icc_self (hI₁ ht), rfl⟩)) (hout₁ t ht), ?_⟩
    rintro ⟨v, hv⟩
    by_cases hq : G.edge e t ∈ h '' unitSquare
    · obtain ⟨y, hy, hye⟩ := hq
      exact hout₁ t ht ⟨y, (mem_innerSquare_iff hη).2 (hG'.vertex v y hy (hv.trans hye.symm)), hye⟩
    · obtain ⟨w, hw, -⟩ := ha.2.2 v (hv ▸ hq)
      exact (G.edge_mem e t (hI₁ ht)).2 ⟨w, hw.trans hv⟩
  have ha₁b₁ : a₁ ≤ b₁ := ha₁.trans (hab.le.trans hb₁)
  obtain ⟨e', ψ, hψ, hψe⟩ := exists_edge_time G' ha₁b₁
    ((continuousOn_graph_edge G e).mono (hI₁.trans Ioo_subset_Icc_self)) hsub
  have hlt : a₁ < b₁ := ha₁.trans_lt (hab.trans_le hb₁)
  have hinj : InjOn ψ (Icc a₁ b₁) := fun t ht t' ht' htt => G.edge_injOn e (hI₁ ht) (hI₁ ht')
    (by rw [← (hψe t ht).2, ← (hψe t' ht').2, htt])
  -- a piece outside the disc fixes the direction and the colour
  obtain ⟨c, d, hcd, hcI, hcout⟩ : ∃ c d, c < d ∧ Icc c d ⊆ Icc a₁ b₁ ∧
      ∀ t ∈ Icc c d, G.edge e t ∉ h '' unitSquare := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((continuousOn_graph_edge G e).mono (hI₁.trans Ioo_subset_Icc_self)) t₀ ht₀
        (hsq.isOpen_compl.mem_nhds hq₀))
    refine ⟨max a₁ (t₀ - δ / 2), min b₁ (t₀ + δ / 2), max_lt (lt_min hlt (by linarith [ht₀.1]))
      (lt_min (by linarith [ht₀.2]) (by linarith)),
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), fun t ht => hball ⟨?_,
        (le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right a₁ (t₀ - δ / 2),
      min_le_right b₁ (t₀ + δ / 2)]
  obtain ⟨e₂, χ, hcol, hχ, -, hχI, hχe⟩ := ha.1.1 e c
    (Ioo_subset_Icc_self (hI₁ (hcI (left_mem_Icc.2 hcd.le)))) d
    (Ioo_subset_Icc_self (hI₁ (hcI (right_mem_Icc.2 hcd.le)))) hcd hcout
  have hsame : ∀ t ∈ Icc c d, e₂ = e' ∧ χ t = ψ t := fun t ht =>
    eq_of_edge_eq G' (hψe t (hcI ht)).1 (hχI ht) ((hψe t (hcI ht)).2.trans (hχe t ht).symm)
  obtain rfl := (hsame c (left_mem_Icc.2 hcd.le)).1
  have hmono : StrictMonoOn ψ (Icc a₁ b₁) := by
    rcases hψ.strictMonoOn_of_injOn_Icc' hlt.le hinj with hm | hm
    · exact hm
    · exfalso
      have h1 := hm (hcI (left_mem_Icc.2 hcd.le)) (hcI (right_mem_Icc.2 hcd.le)) hcd
      rw [← (hsame c (left_mem_Icc.2 hcd.le)).2, ← (hsame d (right_mem_Icc.2 hcd.le)).2] at h1
      exact h1.not_gt (hχ (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd)
  exact IsTraced.mono ⟨e₂, ψ, hcol, hmono, hψ, fun t ht => Ioo_subset_Icc_self (hψe t ht).1,
    fun t ht => (hψe t ht).2⟩ ha₁ hb₁

/-- One direction of `agreeOutside_innerSquare`. -/
theorem occursOutside_innerSquare (G G' : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L) {η : ℝ} (hη : 0 < η)
    (hG : IsRadial G.toGraphData h L η) (hG' : IsRadial G'.toGraphData h L η)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    G.toGraphData.OccursOutside G'.toGraphData (h '' innerSquare η) := by
  have hvert : ∀ v, G.vertex v ∉ h '' innerSquare η → G.vertex v ∉ h '' unitSquare :=
    fun v hv ⟨y, hy, hye⟩ =>
      hv ⟨y, (mem_innerSquare_iff hη).2 (hG.vertex v y hy hye.symm), hye⟩
  refine ⟨fun e a ha₀ b hb₀ hab hout => ?_, fun v hv => ha.1.2 v (hvert v hv)⟩
  have hsq : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  -- near an end the edge is outside the disc
  have hend : ∀ t₀ ∈ Icc a b, t₀ = 0 ∨ t₀ = 1 →
      ∃ δ > (0 : ℝ), δ < b - a ∧ ∀ t ∈ Icc a b, |t - t₀| ≤ δ → G.edge e t ∉ h '' unitSquare := by
    intro t₀ ht₀ hor
    have hev : G.edge e t₀ ∉ h '' unitSquare := by
      have := hout t₀ ht₀
      rcases hor with rfl | rfl
      · rw [G.edge_zero] at this ⊢
        exact hvert _ this
      · rw [G.edge_one] at this ⊢
        exact hvert _ this
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((continuousOn_graph_edge G e).mono (Icc_subset_Icc ha₀.1 hb₀.2)) t₀ ht₀
        (hsq.isOpen_compl.mem_nhds hev))
    refine ⟨min (δ / 2) ((b - a) / 2), lt_min (half_pos hδ) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun t ht htd => hball ⟨?_, ht⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith [htd.trans (min_le_left _ _)]
  -- an inner time outside the disc is not at a vertex of the other graph
  have hnv : ∀ t ∈ Ioo (0 : ℝ) 1, G.edge e t ∉ h '' unitSquare →
      G.edge e t ∉ range G'.vertex := fun t ht hq ⟨v, hv⟩ => by
    obtain ⟨w, hw, -⟩ := ha.2.2 v (hv ▸ hq)
    exact (G.edge_mem e t ht).2 ⟨w, hw.trans hv⟩
  have hright : ∀ c ∈ Icc a b, 0 < c → c < b →
      IsTraced G.toGraphData G'.toGraphData e c b := by
    intro c hc hc0 hcb
    rcases hb₀.2.lt_or_eq with hb1 | rfl
    · exact isTraced_of_radial G G' hd H hη hG hG' ha hcb
        (fun t ht => ⟨hc0.trans_le ht.1, ht.2.trans_lt hb1⟩)
        fun t ht => hout t ⟨hc.1.trans ht.1, ht.2⟩
    obtain ⟨δ, hδ, -, hq⟩ := hend 1 (right_mem_Icc.2 hab.le) (.inr rfl)
    obtain ⟨m, hcm, hm1, hmδ⟩ : ∃ m, c < m ∧ m < 1 ∧ 1 - δ ≤ m :=
      ⟨max ((c + 1) / 2) (1 - δ), lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith), le_max_right _ _⟩
    have hout' : ∀ t ∈ Icc m 1, G.edge e t ∉ h '' unitSquare := fun t ht =>
      hq t ⟨(hc.1.trans hcm.le).trans ht.1, ht.2⟩ (by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    refine isTraced_append G' hcm hm1
      (hnv m ⟨hc0.trans hcm, hm1⟩ (hout' m (left_mem_Icc.2 hm1.le)))
      (isTraced_of_radial G G' hd H hη hG hG' ha hcm
        (fun t ht => ⟨hc0.trans_le ht.1, ht.2.trans_lt hm1⟩)
        fun t ht => hout t ⟨hc.1.trans ht.1, ht.2.trans hm1.le⟩)
      (ha.1.1 e m ⟨(hc0.trans hcm).le, hm1.le⟩ 1 (right_mem_Icc.2 zero_le_one) hm1 hout')
  rcases ha₀.1.lt_or_eq with ha1 | rfl
  · exact hright a (left_mem_Icc.2 hab.le) ha1 hab
  obtain ⟨δ, hδ, hδb, hq⟩ := hend 0 (left_mem_Icc.2 hab.le) (.inl rfl)
  have hδb' : δ < b := by linarith
  have hout' : ∀ t ∈ Icc (0 : ℝ) δ, G.edge e t ∉ h '' unitSquare := fun t ht =>
    hq t ⟨ht.1, ht.2.trans hδb'.le⟩ (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  exact isTraced_append G' hδ hδb'
    (hnv δ ⟨hδ, hδb'.trans_le hb₀.2⟩ (hout' δ (right_mem_Icc.2 hδ.le)))
    (ha.1.1 e 0 (left_mem_Icc.2 zero_le_one) δ ⟨hδ.le, (hδb'.trans_le hb₀.2).le⟩ hδ hout')
    (hright δ ⟨hδ.le, hδb'.le⟩ hδ hδb')

/-- **Graphs that agree outside a disc and are radial near its sides agree outside the inner
square.** -/
theorem agreeOutside_innerSquare (G G' : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L)
    (H' : HasLegs G'.toGraphData h unitSquare L) {η : ℝ} (hη : 0 < η)
    (hG : IsRadial G.toGraphData h L η) (hG' : IsRadial G'.toGraphData h L η)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    G.toGraphData.AgreeOutside G'.toGraphData (h '' innerSquare η) :=
  ⟨occursOutside_innerSquare G G' hd H hη hG hG' ha,
    occursOutside_innerSquare G' G hd H' hη hG' hG ⟨ha.2, ha.1⟩⟩

end BordismPresentation.StringNets
