import Canon.Lemmas.BordismPresentation.StringNet.Marked.Leg
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameLegs
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameSupport
import Canon.Lemmas.Published5.StringNet.Near
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Graphs near a marked point

Near the start of a leg a coloured graph is this leg. So two graphs with legs of the same colours
along the same paths agree near the starts of the legs, and in small discs round its marked points a
graph consists of its legs.

## Main definitions

* `BordismPresentation.StringNets.IsLegNear`: near a point a graph is only a leg.

## Main results

* `BordismPresentation.StringNets.agreeNear_of_hasLegAlong`: graphs with the same leg agree near its
  start.
* `BordismPresentation.StringNets.eventually_agree_strands`: a graph in small discs round its marked
  points.
* `BordismPresentation.StringNets.eventually_isEmbeddedDisc`: a disc without marked points avoids
  small discs round them.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open Published5.StringNet (AgreeNear strands strandEnd vertex_strandEnd halfEdges_strandEnd
  exists_strandEnd exists_of_mem_support_strands)
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {γ : ℝ → S} {X : C} {ε ε' : ℝ}

omit [Preadditive C] in
/-- Near a one-valent vertex a graph is a short piece of the edge there. -/
theorem exists_nhds_leg (G : ColouredGraph C σ U) {p : Fin G.numVertices} {e : Fin G.numEdges}
    (hp : G.halfEdges p = [(e, true)]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N ∈ 𝓝 (G.vertex p), (∀ w, G.vertex w ∈ N → w = p) ∧
      ∀ e', ∀ t ∈ Icc (0 : ℝ) 1, G.edge e' t ∈ N → e' = e ∧ t < δ := by
  have := σ.t2Space
  have hend : ∀ e' (t : ℝ), t ∈ Icc (0 : ℝ) 1 → G.edge e' t = G.vertex p → e' = e ∧ t = 0 := by
    intro e' t ht h
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · have : (e', true) ∈ G.halfEdges p := (G.mem_halfEdges _ _).2
        (G.vertex_injective ((G.edge_zero e').symm.trans h))
      simp only [hp, List.mem_singleton, Prod.mk.injEq, and_true] at this
      exact ⟨this, rfl⟩
    · have : (e', false) ∈ G.halfEdges p := (G.mem_halfEdges _ _).2
        (G.vertex_injective ((G.edge_one e').symm.trans h))
      simp [hp] at this
    · exact ((G.edge_mem e' t ht).2 ⟨p, h.symm⟩).elim
  let T : Fin G.numEdges → Set ℝ := fun e' => {t | t ∈ Icc (0 : ℝ) 1 ∧ (e' = e → δ ≤ t)}
  let K : Set S := G.vertex '' {p}ᶜ ∪ ⋃ e', G.edge e' '' T e'
  have hT : ∀ e', IsCompact (T e') := fun e' => by
    by_cases h : e' = e
    · have : T e' = Icc 0 1 ∩ Ici δ := ext fun t => by simp [T, h]
      exact this ▸ isCompact_Icc.inter_right isClosed_Ici
    · have : T e' = Icc 0 1 := ext fun t => by simp [T, h]
      exact this ▸ isCompact_Icc
  have hK : IsClosed K := (toFinite _).isClosed.union (isClosed_iUnion_of_finite fun e' =>
    ((hT e').image_of_continuousOn
      ((continuousOn_graph_edge G e').mono fun t ht => ht.1)).isClosed)
  refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds ?_, fun w hw => ?_, fun e' t ht h => ?_⟩
  · rintro (⟨w, hw, h⟩ | h)
    · exact hw (G.vertex_injective h)
    · obtain ⟨e', t, ht, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hend e' t ht.1 h
      exact (ht.2 rfl).not_gt hδ
  · by_contra hne
    exact hw (.inl ⟨w, hne, rfl⟩)
  · by_contra hne
    exact h (.inr (mem_iUnion.2 ⟨e', t, ⟨ht, fun he => le_of_not_gt fun hlt => hne ⟨he, hlt⟩⟩,
      rfl⟩))

/-- **Two graphs with a leg of the same colour along the same path agree near its start.** -/
theorem agreeNear_of_hasLegAlong {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'}
    (hε : 0 < ε) (h : HasLegAlong G.toGraphData γ X ε) (hε' : 0 < ε')
    (h' : HasLegAlong G'.toGraphData γ X ε') :
    AgreeNear (γ 0) G.toGraphData G'.toGraphData := by
  suffices key : ∀ {U U' : Set S} {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {ε ε' : ℝ},
      0 < ε → HasLegAlong G.toGraphData γ X ε → 0 < ε' → HasLegAlong G'.toGraphData γ X ε' →
      ∃ N ∈ 𝓝 (γ 0), ∀ K, Nᶜ ⊆ K → G.OccursOutside G'.toGraphData K by
    obtain ⟨N, hN, h₁⟩ := key hε h hε' h'
    obtain ⟨N', hN', h₂⟩ := key hε' h' hε h
    exact ⟨N ∩ N', inter_mem hN hN', h₁ _ (compl_subset_compl.2 inter_subset_left),
      h₂ _ (compl_subset_compl.2 inter_subset_right)⟩
  intro U U' G G' ε ε' hε h hε' h'
  obtain ⟨p, e, hp, hpe, hpc, heX, ψ, h0, hm, hc, hI, hψ⟩ := h
  obtain ⟨p', e', hp', hpe', hpc', heX', ψ', h0', hm', hc', hI', hψ'⟩ := h'
  have hl : Icc 0 (min (min ε ε') 1) ⊆ Icc 0 ε :=
    Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _))
  have hr : Icc 0 (min (min ε ε') 1) ⊆ Icc 0 ε' :=
    Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ, χ, hχ0, hχm, hχc, hχI, hχ⟩ := SameStart.exists_time (γ := G.edge e)
    (γ' := G'.edge e') ⟨min (min ε ε') 1, ⟨lt_min (lt_min hε hε') one_pos, min_le_right _ _⟩, ψ, ψ',
      ⟨h0, hm.mono hl, hc.mono hl, hI.mono_left hl⟩, ⟨h0', hm'.mono hr, hc'.mono hr,
        hI'.mono_left hr⟩, fun t ht => (hψ t (hl ht)).trans (hψ' t (hr ht)).symm⟩
  obtain ⟨N, hN, hNv, hNe⟩ := exists_nhds_leg G hpe hδ.1
  refine ⟨N, hp ▸ hN, fun K hK => ⟨fun e₁ a ha b hb hab hn => ?_, fun w hw => ?_⟩⟩
  · have hin : ∀ t ∈ Icc a b, e₁ = e ∧ t < δ := fun t ht =>
      hNe e₁ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ (by_contra fun h => hn t ht (hK h))
    obtain ⟨rfl, -⟩ := hin a (left_mem_Icc.2 hab.le)
    have hsub : Icc a b ⊆ Icc 0 δ := fun t ht => ⟨ha.1.trans ht.1, (hin t ht).2.le⟩
    exact ⟨e', χ, heX'.trans heX.symm, hχm.mono hsub, hχc.mono hsub, hχI.mono_left hsub,
      fun t ht => hχ t (hsub ht)⟩
  · obtain rfl := hNv w (by_contra fun h => hw (hK h))
    refine ⟨p', hp'.trans hp.symm, by simp [GraphData.ends, hpe, hpe', heX, heX'],
      by rw [hpc, hpc', Limits.zero_comp], fun i a ha => ?_⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ a = (e, true) := by
      rw [hpe] at ha
      rcases i with - | i
      · exact ⟨rfl, (Option.some.inj ha).symm⟩
      · simp at ha
    exact ⟨(e', true), by simp [hpe'], δ, hδ, χ, hχ0, hχm, hχc, hχI, hχ⟩

/-! ### Several legs -/

/-- Near the start of `γ` the graph is only a leg along `γ` with the colour `X`. -/
def IsLegNear (G : GraphData C S) (γ : ℝ → S) (X : C) : Prop :=
  ∃ (p : Fin G.numVertices) (e : Fin G.numEdges), G.vertex p = γ 0 ∧ G.halfEdges p = [(e, true)] ∧
    G.vertexColour p = 0 ∧ G.colour e = X ∧ SameStart (G.edge e) γ ∧
    ∀ δ > 0, ∃ N ∈ 𝓝 (γ 0), (∀ w, G.vertex w ∈ N → w = p) ∧
      ∀ e', ∀ t ∈ Icc (0 : ℝ) 1, G.edge e' t ∈ N → e' = e ∧ t < δ

/-- A coloured graph is near the start of a leg only this leg. -/
theorem HasLegAlong.isLegNear {G : ColouredGraph C σ U} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (h : HasLegAlong G.toGraphData γ X ε) : IsLegNear G.toGraphData γ X := by
  obtain ⟨p, e, hp, hpe, hpc, heX, ψ, h0, hm, hc, hI, hψ⟩ := h
  exact ⟨p, e, hp, hpe, hpc, heX, .symm (.of_time ⟨ε, hε, ψ, h0, hm, hc, hI, hψ⟩),
    fun δ hδ => hp ▸ exists_nhds_leg G hpe hδ⟩

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Strands that do not meet are near their starts only one strand. -/
theorem isLegNear_strands [T2Space S] {L : List ((ℝ → S) × C)}
    (hL : L.Pairwise fun p q => Disjoint (p.1 '' Icc 0 1) (q.1 '' Icc 0 1))
    (hc : ∀ p ∈ L, ContinuousOn p.1 (Icc 0 1) ∧ InjOn p.1 (Icc 0 1)) {q : (ℝ → S) × C}
    (hq : q ∈ L) : IsLegNear (strands L) q.1 q.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  refine ⟨strandEnd L ⟨i, hi⟩ true, ⟨i, hi⟩, vertex_strandEnd L ⟨i, hi⟩ true,
    halfEdges_strandEnd L ⟨i, hi⟩ true, rfl, rfl, .of_time ⟨1, ⟨one_pos, le_rfl⟩, id, rfl,
      strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t _ => rfl⟩, fun δ hδ => ?_⟩
  let T : Fin L.length → Set ℝ := fun j =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ (j = ⟨i, hi⟩ → min δ 1 ≤ t)}
  let K : Set S := ⋃ j, L[j].1 '' T j
  have hT : ∀ j, IsCompact (T j) := fun j => by
    by_cases h : j = ⟨i, hi⟩
    · have : T j = Icc 0 1 ∩ Ici (min δ 1) := ext fun t => by simp [T, h]
      exact this ▸ isCompact_Icc.inter_right isClosed_Ici
    · have : T j = Icc 0 1 := ext fun t => by simp [T, h]
      exact this ▸ isCompact_Icc
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => ((hT j).image_of_continuousOn
    ((hc _ (L.getElem_mem j.2)).1.mono fun t ht => ht.1)).isClosed
  refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds fun h => ?_, fun w hw => ?_, fun j t ht h => ?_⟩
  · obtain ⟨j, t, ht, h⟩ := mem_iUnion.1 h
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      have := (hc _ (L.getElem_mem hi)).2 ht.1 ⟨le_rfl, zero_le_one⟩ h
      exact (lt_min hδ one_pos).not_ge (this ▸ ht.2 rfl)
    · have hne : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      have := List.pairwise_iff_getElem.1 hL
      rcases hne.lt_or_gt with hlt | hlt
      · exact disjoint_left.1 (this j i j.2 hi hlt) ⟨t, ht.1, h⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact disjoint_left.1 (this i j hi j.2 hlt) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨t, ht.1, h⟩
  · obtain ⟨j, b, rfl⟩ := exists_strandEnd L w
    rw [vertex_strandEnd] at hw
    by_contra hne
    refine hw (mem_iUnion.2 ⟨j, cond b 0 1, ⟨by cases b <;> simp, ?_⟩, rfl⟩)
    rintro rfl
    cases b
    · exact min_le_right _ _
    · exact (hne rfl).elim
  · by_contra hne
    exact h (mem_iUnion.2 ⟨j, t, ⟨ht, fun he => (min_le_left _ _).trans
      (le_of_not_gt fun hlt => hne ⟨he, hlt⟩)⟩, rfl⟩)

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **Graphs with the same legs agree near the starts of the legs.** -/
theorem exists_agreeOutside_of_isLegNear {ι : Type*} {G G' : GraphData C S} {v : ι → ℝ → S}
    {V : ι → C} (hv : Function.Injective fun i => v i 0) (h : ∀ i, IsLegNear G (v i) (V i))
    (h' : ∀ i, IsLegNear G' (v i) (V i)) : ∃ N : ι → Set S, (∀ i, N i ∈ 𝓝 (v i 0)) ∧
      ∀ K, (⋃ i, N i)ᶜ ⊆ K → G.AgreeOutside G' K := by
  suffices key : ∀ {G G' : GraphData C S}, (∀ i, IsLegNear G (v i) (V i)) →
      (∀ i, IsLegNear G' (v i) (V i)) → ∃ N : ι → Set S, (∀ i, N i ∈ 𝓝 (v i 0)) ∧
        ∀ K, (⋃ i, N i)ᶜ ⊆ K → G.OccursOutside G' K by
    obtain ⟨N, hN, h₁⟩ := key h h'
    obtain ⟨N', hN', h₂⟩ := key h' h
    exact ⟨fun i => N i ∩ N' i, fun i => inter_mem (hN i) (hN' i), fun K hK =>
      ⟨h₁ K ((compl_subset_compl.2 (iUnion_mono fun i => inter_subset_left)).trans hK),
        h₂ K ((compl_subset_compl.2 (iUnion_mono fun i => inter_subset_right)).trans hK)⟩⟩
  intro G G' h h'
  choose p e hp hpe hpc heX hs hN using h
  choose p' e' hp' hpe' hpc' heX' hs' hN' using h'
  choose δ hδ χ hχ0 hχm hχc hχI hχ using fun i => ((hs i).trans (hs' i).symm).exists_time
  choose N hN hNv hNe using fun i => hN i (δ i) (hδ i).1
  refine ⟨N, hN, fun K hK => ⟨fun e₁ a ha b hb hab hn => ?_, fun w hw => ?_⟩⟩
  · have hin : ∀ t ∈ Icc a b, ∃ i, e₁ = e i ∧ t < δ i := fun t ht => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (by_contra fun h => hn t ht (hK h))
      exact ⟨i, hNe i e₁ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hi⟩
    have h0 : ∀ i, G.edge (e i) 0 = v i 0 := fun i => by
      obtain ⟨ε, hε, θ, hθ, -, -, -, h⟩ := (hs i).exists_time
      rw [← h 0 ⟨le_rfl, hε.1.le⟩, hθ]
    obtain ⟨i, rfl, -⟩ := hin a (left_mem_Icc.2 hab.le)
    have hsub : Icc a b ⊆ Icc 0 (δ i) := fun t ht => by
      obtain ⟨j, hj, hlt⟩ := hin t ht
      obtain rfl : i = j := hv ((h0 i).symm.trans ((congrFun (congrArg G.edge hj) 0).trans (h0 j)))
      exact ⟨ha.1.trans ht.1, hlt.le⟩
    exact ⟨e' i, χ i, (heX' i).trans (heX i).symm, (hχm i).mono hsub, (hχc i).mono hsub,
      (hχI i).mono_left hsub, fun t ht => hχ i t (hsub ht)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (by_contra fun h => hw (hK h))
    obtain rfl := hNv i w hi
    refine ⟨p' i, (hp' i).trans (hp i).symm, by simp [GraphData.ends, hpe, hpe', heX, heX'],
      by rw [hpc, hpc', Limits.zero_comp], fun n a ha => ?_⟩
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ a = (e i, true) := by
      rw [hpe] at ha
      rcases n with - | n
      · exact ⟨rfl, (Option.some.inj ha).symm⟩
      · simp at ha
    exact ⟨(e' i, true), by simp [hpe'], δ i, hδ i, χ i, hχ0 i, hχm i, hχc i, hχI i, hχ i⟩

/-- **A graph with legs consists of them near their starts**: it agrees with the strands outside a
compact set that avoids neighbourhoods of the starts. -/
theorem exists_isCompact_agree_strands {ι : Type*} (G : ColouredGraph C σ U) {v : ι → ℝ → S}
    {V : ι → C} (hv : Function.Injective fun i => v i 0)
    (hG : ∀ i, ∃ ε ∈ Ioc (0 : ℝ) 1, HasLegAlong G.toGraphData (v i) (V i) ε)
    {L : List ((ℝ → S) × C)}
    (hL : L.Pairwise fun p q => Disjoint (p.1 '' Icc 0 1) (q.1 '' Icc 0 1))
    (hc : ∀ p ∈ L, ContinuousOn p.1 (Icc 0 1) ∧ InjOn p.1 (Icc 0 1)) (hvL : ∀ i, (v i, V i) ∈ L) :
    ∃ N : ι → Set S, (∀ i, IsOpen (N i) ∧ v i 0 ∈ N i) ∧ ∃ K, IsCompact K ∧
      Disjoint K (⋃ i, N i) ∧ G.AgreeOutside (strands L) K := by
  have := σ.t2Space
  obtain ⟨N, hN, h⟩ := exists_agreeOutside_of_isLegNear (G := G.toGraphData) hv
    (fun i => let ⟨_, hε, h⟩ := hG i; h.isLegNear hε)
    fun i => isLegNear_strands hL hc (hvL i)
  have hopen : IsOpen (⋃ i, interior (N i)) := isOpen_iUnion fun _ => isOpen_interior
  have hs : IsCompact (⋃ i : Fin L.length, L[i].1 '' Icc 0 1) := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (hc _ (L.getElem_mem i.2)).1
  refine ⟨fun i => interior (N i), fun i => ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 (hN i)⟩,
    (G.support ∪ ⋃ i : Fin L.length, L[i].1 '' Icc 0 1) \ ⋃ i, interior (N i), ?_,
    disjoint_sdiff_left, AgreeOutside.of_support (h _ (compl_subset_compl.2
      (iUnion_mono fun i => interior_subset))) (fun x hx => ⟨.inl hx.1, hx.2⟩) fun x hx => ?_⟩
  · exact ((isCompact_support G).union hs).diff hopen
  · obtain ⟨p, hp, t, ht, rfl⟩ := exists_of_mem_support_strands hx.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨.inr (mem_iUnion.2 ⟨⟨i, hi⟩, t, ht, rfl⟩), hx.2⟩

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Small boxes round the centre of a disc are in every neighbourhood of its centre. -/
theorem eventually_image_centredBox_subset {g : ℂ → S} (hg : IsEmbeddedDisc σ U g) {N : Set S}
    (hN : N ∈ 𝓝 (g squareCentre)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g '' centredBox squareCentre t ⊆ N := by
  have hc : ContinuousAt g squareCentre := (continuousOn_disc hg).continuousAt
    (mem_of_superset (isOpen_openUnitSquare.mem_nhds squareCentre_mem) openUnitSquare_subset)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hc hN)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with t ht
  rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
  refine hb (mem_ball_iff_norm.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_))
  have h5 : |(z - squareCentre).re| ≤ t := abs_le.2 ⟨by rw [Complex.sub_re]; linarith,
    by rw [Complex.sub_re]; linarith⟩
  have h6 : |(z - squareCentre).im| ≤ t := abs_le.2 ⟨by rw [Complex.sub_im]; linarith,
    by rw [Complex.sub_im]; linarith⟩
  linarith [ht.2]

/-- **Small discs meet a marked graph in its legs only.** -/
theorem eventually_agree_strands {ι : Type*} [Finite ι] {P : Set S} {v : ι → ℝ → S} {V : ι → C}
    {G : ColouredGraph C σ U} (hG : IsMarkedGraph P v V G.toGraphData) {g : ι → ℂ → S}
    (hg : ∀ i, IsEmbeddedDisc σ univ (g i)) (hgv : ∀ i, g i squareCentre = v i 0)
    (hv : Function.Injective fun i => v i 0) {L : List ((ℝ → S) × C)}
    (hL : L.Pairwise fun p q => Disjoint (p.1 '' Icc 0 1) (q.1 '' Icc 0 1))
    (hc : ∀ p ∈ L, ContinuousOn p.1 (Icc 0 1) ∧ InjOn p.1 (Icc 0 1)) (hvL : ∀ i, (v i, V i) ∈ L) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ K ⊆ (⋃ i, g i '' centredBox squareCentre t)ᶜ, IsCompact K ∧
      G.AgreeOutside (strands L) K := by
  obtain ⟨N, hN, K, hK, hKN, h⟩ := exists_isCompact_agree_strands G hv (isMarkedGraph_iff.1 hG).1
    hL hc hvL
  filter_upwards [eventually_all.2 fun i => eventually_image_centredBox_subset (hg i)
    (hgv i ▸ (hN i).1.mem_nhds (hN i).2)] with t ht
  exact ⟨K, subset_compl_iff_disjoint_right.2 (hKN.mono_right (iUnion_mono ht)), hK, h⟩

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **A disc without marked points avoids small discs round them.** -/
theorem eventually_isEmbeddedDisc {ι : Type*} [Finite ι] {P : Set S} {g : ι → ℂ → S}
    (hg : ∀ i, IsEmbeddedDisc σ univ (g i)) (hP : ∀ i, g i squareCentre ∈ P) {h : ℂ → S}
    (hh : IsEmbeddedDisc σ Pᶜ h) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsEmbeddedDisc σ (⋃ i, g i '' centredBox squareCentre t)ᶜ h := by
  have := σ.t2Space
  have hK : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hh)).isClosed
  filter_upwards [eventually_all.2 fun i => eventually_image_centredBox_subset (hg i)
    (hK.isOpen_compl.mem_nhds fun ⟨z, hz, e⟩ => hh.mapsTo hz (e ▸ hP i))] with t ht
  refine ⟨hh.isPLMap, hh.injOn, fun z hz hm => ?_, hh.positive⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  exact ht i hi ⟨z, hz, rfl⟩

end BordismPresentation.StringNets
