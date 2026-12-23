import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegSquare
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local

/-!
# Small loops round a marked point

A graph with a small loop round a marked point is determined by the graph, up to agreement, and a
change of the graph off the small disc is a change of the graph with the loop. So small loops round
a marked point are a linear function of string nets with marked points.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.agreeOutside`: graphs with small loops agree where the
  graphs do.
* `BordismPresentation.StringNets.IsCrossLoop.markedMk_eq`: a graph has one small loop of each size.
* `BordismPresentation.StringNets.eventually_crossLoop_of_span`: small loops are determined by a
  spanning set of graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u a

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {τ r : ℝ} {y : Center C} {A : C} {G G' : GraphData C S}

/-- The points of the rim from any of its points on. -/
theorem exists_rim_fract_eq (τ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, rim (Int.fract (τ + t)) = rim s := by
  refine ⟨Int.fract (s - τ), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [show τ + Int.fract (s - τ) = s - (⌊s - τ⌋ : ℝ) by rw [Int.fract]; ring, Int.fract_sub_intCast]
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [Int.fract_one, RimLoop.rim_zero, RimLoop.rim_one]
  · rw [Int.fract_eq_self.2 ⟨hs.1, h1⟩]

/-- In the small disc a graph with a cross loop has the edge from the marked point and the loop. -/
theorem IsCrossLoop.eq_or_eq {L : ColouredGraph C σ U} (H : IsCrossLoop h τ r y A G L.toGraphData)
    {e l : Fin L.numEdges} (he : ∀ t ∈ Icc (0 : ℝ) 1,
      L.edge e t = shrunkDisc h r (AffineMap.lineMap squareCentre (rim τ) t) ∧
      L.edge l t = shrunkDisc h r (rim (Int.fract (τ + t)))) {i : Fin L.numEdges} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hi : L.edge i t ∈ shrunkDisc h r '' unitSquare) : i = e ∨ i = l := by
  obtain ⟨z, hz | ⟨s, hs, rfl⟩, hzi⟩ :=
    H.support_subset ⟨edge_mem_support _ i (Ioo_subset_Icc_self ht), hi⟩
  · rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact .inl (eq_of_edge_eq L ht hu (hzi.symm.trans (he u hu).1.symm)).1.symm
  · obtain ⟨u, hu, hus⟩ := exists_rim_fract_eq τ hs
    exact .inr (eq_of_edge_eq L ht hu (hzi.symm.trans (hus ▸ (he u hu).2.symm))).1.symm

omit [PivotalCategoryB C] in
/-- An edge that is traced from a vertex of the other graph on begins there as a half-edge. -/
theorem exists_half_edge_of_isTraced {L : GraphData C S} (L' : ColouredGraph C σ U')
    {e : Fin L.numEdges} {ε : ℝ} (hε : 0 < ε) (ht : IsTraced L L'.toGraphData e 0 ε)
    {w : Fin L'.numVertices} (hw : L'.vertex w = L.edge e 0) :
    ∃ j, (j, true) ∈ L'.halfEdges w ∧ ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
      ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) ε, L'.edge j (ψ t) = L.edge e t := by
  obtain ⟨j, ψ, -, hm, hc, hI, he⟩ := ht
  have hl : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hr : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  have h0 : ψ 0 = 0 := by
    by_contra h0
    exact (L'.edge_mem j (ψ 0) ⟨(hI hl).1.lt_of_ne' h0, (hm hl hr hε).trans_le (hI hr).2⟩).2
      ⟨w, hw.trans (he 0 hl).symm⟩
  refine ⟨j, (L'.mem_halfEdges w (j, true)).2 (L'.vertex_injective ?_), ψ, h0, hm, hc, hI, he⟩
  rw [← L'.edge_zero, ← h0, he 0 hl, hw]

/-- One direction of the agreement of graphs with small loops. -/
theorem IsCrossLoop.occursOutside [T2Space S] {K : Set S} (L : ColouredGraph C σ U)
    (L' : ColouredGraph C σ U') (H : IsCrossLoop h τ r y A G L.toGraphData)
    (H' : IsCrossLoop h τ r y A G' L'.toGraphData)
    (hc : ∀ w w', L.vertex w = h squareCentre → L'.vertex w' = h squareCentre →
      ∀ he : L.ends w = L'.ends w', L.vertexColour w ≫ castLine he = L'.vertexColour w')
    (hK : IsClosed K) (ha : G.AgreeOutside G' K) : L.OccursOutside L'.toGraphData K := by
  set B := shrunkDisc h r '' unitSquare
  have hag : L.AgreeOutside L'.toGraphData (K ∪ B) :=
    AgreeOutside.trans (agreeOutside_mono subset_union_right H.agree.symm)
      (AgreeOutside.trans (agreeOutside_mono subset_union_left ha)
        (agreeOutside_mono subset_union_right H'.agree))
  obtain ⟨p, q, e, l, e₁, hp, hq, hB, hep, heq, hel, hends, hcol⟩ := H.exists_loop
  obtain ⟨p', q', e', l', e₁', hp', hq', hB', hep', heq', hel', hends', hcol'⟩ := H'.exists_loop
  have hcol₂ : ∀ {H : GraphData C S} {w : Fin H.numVertices} {a b c : Fin H.numEdges},
      H.halfEdges w = [(a, false), (b, false), (c, true), (b, true)] →
      H.ends w = [(y.1, false), (A, false), (y.1, true), (A, true)] →
      H.colour a = y.1 ∧ H.colour b = A := fun h₁ h₂ => by
    rw [GraphData.ends, h₁] at h₂
    exact ⟨congrArg Prod.fst (List.cons.inj h₂).1,
      congrArg Prod.fst (List.cons.inj (List.cons.inj h₂).2).1⟩
  have hce := hcol₂ heq hends
  have hce' := hcol₂ heq' hends'
  -- the edges
  have hedge : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      (∀ t ∈ Icc a b, L.edge i t ∉ K) → IsTraced L.toGraphData L'.toGraphData i a b := by
    intro i a ha b hb hab hn
    refine isTraced_of_interior L L' ha.1 hb.2 hab ?_ ?_
    · rintro t ht ⟨w, hw⟩
      refine (L.edge_mem i t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 ?_
      by_cases hwB : L'.vertex w ∈ B
      · rcases hB' w hwB with rfl | rfl
        · exact ⟨p, hp.trans (hp'.symm.trans hw)⟩
        · exact ⟨q, hq.trans (hq'.symm.trans hw)⟩
      · obtain ⟨w', hw', -⟩ := hag.2.2 w fun hwK => hwK.elim
          (fun h => hn t (Ioo_subset_Icc_self ht) (hw ▸ h)) hwB
        exact ⟨w', hw'.trans hw⟩
    · intro s u has hsu hub
      have hI : ∀ t ∈ Icc s u, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
        ⟨ha.1.trans_lt (has.trans_le ht.1), (ht.2.trans_lt hub).trans_le hb.2⟩
      have hid : ∀ j, L'.colour j = L.colour i → (∀ t ∈ Icc (0 : ℝ) 1, L'.edge j t = L.edge i t) →
          IsTraced L.toGraphData L'.toGraphData i s u := fun j hj he =>
        ⟨j, id, hj, strictMonoOn_id, continuousOn_id, fun t ht => Ioo_subset_Icc_self (hI t ht),
          fun t ht => he t (Ioo_subset_Icc_self (hI t ht))⟩
      by_cases hie : i = e
      · subst hie
        exact hid e' (hce'.1.trans hce.1.symm) fun t ht => (hel' t ht).1.trans (hel t ht).1.symm
      by_cases hil : i = l
      · subst hil
        exact hid l' (hce'.2.trans hce.2.symm) fun t ht => (hel' t ht).2.trans (hel t ht).2.symm
      refine hag.1.1 i s (Ioo_subset_Icc_self (hI s ⟨le_rfl, hsu.le⟩)) u
        (Ioo_subset_Icc_self (hI u ⟨hsu.le, le_rfl⟩)) hsu fun t ht hKt => hKt.elim
          (hn t ⟨has.le.trans ht.1, ht.2.trans hub.le⟩) fun h => ?_
      exact (H.eq_or_eq hel (hI t ht) h).elim hie hil
  refine ⟨hedge, fun w hw => ?_⟩
  by_cases hwB : L.vertex w ∉ B
  · exact hag.1.2 w fun h => h.elim hw hwB
  have hgerm : ∀ {x : Fin L.numEdges × Bool} {x' : Fin L'.numEdges × Bool},
      (∀ t ∈ Icc (0 : ℝ) 1, L'.germ x' t = L.germ x t) →
      ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
        ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) ε, L'.germ x' (ψ t) = L.germ x t := fun h =>
    ⟨1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, h⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases hB w (not_not.1 hwB) with rfl | rfl
  · have he : L.ends w = L'.ends p' := by simp [GraphData.ends, hep, hep', hce.1, hce'.1]
    refine ⟨p', hp'.trans hp.symm, he, hc w p' hp hp' he, fun i x hx => ?_⟩
    rw [hep] at hx
    obtain _ | i := i
    · obtain rfl := Option.some.inj hx
      exact ⟨(e', true), by simp [hep'], hgerm fun t ht => (hel' t ht).1.trans (hel t ht).1.symm⟩
    · simp at hx
  · refine ⟨q', hq'.trans hq.symm, hends.trans hends'.symm, ?_, fun i x hx => ?_⟩
    · rw [← cancel_mono (castLine hends'), hcol', ← hcol, Category.assoc, eqToHom_trans]
    rw [heq] at hx
    rw [heq']
    match i, hx with
    | 0, hx =>
      obtain rfl := Option.some.inj hx
      exact ⟨_, rfl, hgerm fun t ht =>
        (hel' _ (hmem t ht)).1.trans (hel _ (hmem t ht)).1.symm⟩
    | 1, hx =>
      obtain rfl := Option.some.inj hx
      exact ⟨_, rfl, hgerm fun t ht =>
        (hel' _ (hmem t ht)).2.trans (hel _ (hmem t ht)).2.symm⟩
    | 3, hx =>
      obtain rfl := Option.some.inj hx
      exact ⟨_, rfl, hgerm fun t ht => (hel' _ ht).2.trans (hel _ ht).2.symm⟩
    | 2, hx =>
      obtain rfl := Option.some.inj hx
      refine ⟨_, rfl, ?_⟩
      -- the edge that goes on
      have hs : L.source e₁ = w := (L.mem_halfEdges w (e₁, true)).1 (by simp [heq])
      have hs0 : L.edge e₁ 0 = L.vertex w := (L.edge_zero e₁).trans (congrArg _ hs)
      have hne : ¬ (e₁ = e ∨ e₁ = l) := by
        rintro (rfl | rfl)
        · have h1 : L.source e₁ = p := (L.mem_halfEdges p (e₁, true)).1 (by simp [hep])
          have h2 := congrArg List.length ((congrArg L.halfEdges (h1.symm.trans hs)).symm.trans hep)
          simp [heq] at h2
        · have := L.nodup_halfEdges w
          simp [heq] at this
      obtain ⟨ε, hε, hεK⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 ε, L.edge e₁ t ∉ K := by
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (continuousOn_graph_edge L e₁ 0 h0
          (hK.isOpen_compl.mem_nhds (hs0 ▸ hw)))
        refine ⟨min 1 (δ / 2), ⟨lt_min one_pos (half_pos hδ), min_le_left _ _⟩, fun t ht => hb ⟨?_,
          ht.1, ht.2.trans (min_le_left _ _)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      obtain ⟨j, hj, ψ, h0, hm, hψc, hψI, hψ⟩ := exists_half_edge_of_isTraced L' hε.1
        (hedge e₁ 0 ⟨le_rfl, zero_le_one⟩ ε ⟨hε.1.le, hε.2⟩ hε.1 hεK)
        (hq'.trans (hq.symm.trans hs0.symm))
      have hjl : j ≠ l' := by
        rintro rfl
        have h2 : ε / 2 ∈ Icc 0 ε := ⟨(half_pos hε.1).le, (half_lt_self hε.1).le⟩
        refine hne (H.eq_or_eq hel ⟨half_pos hε.1, (half_lt_self hε.1).trans_le hε.2⟩ ?_)
        rw [← hψ _ h2, (hel' _ (hψI h2)).2]
        exact mem_image_of_mem _ (rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
      obtain rfl : j = e₁' := by simpa [heq', hjl] using hj
      exact ⟨ε, hε, ψ, h0, hm, hψc, hψI, hψ⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The small discs shrink to their centre. -/
theorem eventually_shrunkDisc_subset (hd : IsEmbeddedDisc σ U h) {O : Set S}
    (hO : O ∈ 𝓝 (h squareCentre)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), shrunkDisc h r '' unitSquare ⊆ O := by
  have hn : unitSquare ∈ 𝓝 squareCentre :=
    mem_of_superset (isOpen_openUnitSquare.mem_nhds squareCentre_mem) openUnitSquare_subset
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1
    ((continuousOn_disc hd).continuousAt hn hO)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
  rintro _ ⟨z, hz, rfl⟩
  have h2 := unitSquare_subset_ball hz
  refine hb ?_
  rw [Metric.mem_ball, dist_eq_norm] at h2 ⊢
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg hr.1.le]
  nlinarith [hr.1, hr.2]

section Marked

variable [Preadditive C] {I : Type a} {P : Set S} {v : I → ℝ → S} {V : I → C}

omit [PivotalCategoryB C] in
/-- The vertex at a marked point has no colour. -/
theorem IsMarkedGraph.vertexColour_eq_zero {L : ColouredGraph C σ U}
    (hL : IsMarkedGraph P v V L.toGraphData) {w : Fin L.numVertices} {i : I}
    (hw : L.vertex w = v i 0) : L.vertexColour w = 0 := by
  obtain ⟨p, -, hp, -, hc, -⟩ := hL.leg i
  obtain rfl := L.vertex_injective (hp.trans hw.symm)
  exact hc

variable [T2Space S] {K : Set S} {L : ColouredGraph C σ U} {L' : ColouredGraph C σ U'} {i : I}

/-- **Small loops round a marked point in graphs that agree outside a closed set.** -/
theorem IsCrossLoop.agreeOutside (hL : IsMarkedGraph P v V L.toGraphData)
    (hL' : IsMarkedGraph P v V L'.toGraphData) (hi : h squareCentre = v i 0)
    (H : IsCrossLoop h τ r y A G L.toGraphData) (H' : IsCrossLoop h τ r y A G' L'.toGraphData)
    (hK : IsClosed K) (ha : G.AgreeOutside G' K) : L.AgreeOutside L'.toGraphData K :=
  have h0 : ∀ {w}, L.vertex w = h squareCentre → L.vertexColour w = 0 := fun hw =>
    hL.vertexColour_eq_zero (hw.trans hi)
  have h0' : ∀ {w}, L'.vertex w = h squareCentre → L'.vertexColour w = 0 := fun hw =>
    hL'.vertexColour_eq_zero (hw.trans hi)
  ⟨H.occursOutside L L' H' (fun _ _ hw hw' _ => by rw [h0 hw, h0' hw', Limits.zero_comp]) hK ha,
    H'.occursOutside L' L H (fun _ _ hw hw' _ => by rw [h0' hw, h0 hw', Limits.zero_comp]) hK
      ha.symm⟩

variable {k : Type w} [Field k] [Linear k C]

/-- Two small loops of one size round a marked point have the same class. -/
theorem IsCrossLoop.markedMk_eq (hP : P.Finite) (hv : ∀ i, v i 0 ∈ P) (hi : h squareCentre = v i 0)
    {G : MarkedGraph σ P v V} {L L' : MarkedGraph σ P v V}
    (H : IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData)
    (H' : IsCrossLoop h τ r y A G.1.toGraphData L'.1.toGraphData) :
    markedMk k L = markedMk k L' := by
  rw [← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph]
  exact (isLocalIn_markedClass hP hv).congr
    (H.agreeOutside L.2 L'.2 hi H' isClosed_empty (agreeOutside_self _ _))

/-- **Small loops respect the relations**: a null combination of graphs with marked points is null
with small loops added as well. -/
theorem eventually_linearCombination_crossLoop_eq_zero (hv : ∀ i, v i 0 ∈ P)
    (hd : IsEmbeddedDisc σ U h) (hi : h squareCentre = v i 0)
    {L : MarkedGraph σ P v V → ℝ → MarkedGraph σ P v V} (hL : ∀ G, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCrossLoop h τ r y A G.1.toGraphData (L G r).1.toGraphData)
    {x : MarkedGraph σ P v V →₀ k} (hx : x ∈ markedNull k σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Finsupp.linearCombination k (fun G => markedMk k (L G r)) x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h h' =>
    filter_upwards [h, h'] with r h h'
    rw [map_add, h, h', add_zero]
  | smul a x _ h =>
    filter_upwards [h] with r h
    rw [map_smul, h, smul_zero]
  | mem x hx =>
    obtain ⟨n, x, G, legs, g, c, hg, hc, ha, h0, rfl⟩ := hx
    have hK : IsClosed (g '' unitSquare) :=
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
    have hO : (g '' unitSquare)ᶜ ∈ 𝓝 (h squareCentre) := hK.isOpen_compl.mem_nhds
      fun ⟨z, hz, e⟩ => hg.mapsTo hz (e ▸ hi ▸ hv i)
    filter_upwards [eventually_shrunkDisc_subset hd hO, eventually_all.2 fun j => hL (G j),
      Ioc_mem_nhdsGT one_pos] with r hr hLr hr1
    have hB : IsClosed (shrunkDisc h r '' unitSquare) :=
      (isCompact_unitSquare.image_of_continuousOn ((continuousOn_disc hd).comp
        (AffineMap.homothety_continuous _ _).continuousOn fun z hz =>
          homothety_mem_unitSquare (Ioc_subset_Icc_self hr1) hz)).isClosed
    have key : (markedNull k σ P v V).mkQ (∑ j, Finsupp.single (L (G j) r) (x j)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨n, x, fun j => L (G j) r, legs, g,
        c, hg, fun j => hasValue_of_agreeOutside hB (hLr j).agree (hc j) isPiece_unitSquare
          (disjoint_right.2 hr), fun j j' => (hLr j).agreeOutside (L (G j) r).2 (L (G j') r).2 hi
            (hLr j') hK (ha j j'), h0, rfl⟩)
    rw [← key, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.linearCombination_single, markedMk, ← map_smul, Finsupp.smul_single', mul_one]

/-- **Small loops are determined by a spanning set of graphs**: when a linear function of the
graphs with a small loop is another one of the graphs without it for a set of graphs that spans the
string nets, then for all graphs. -/
theorem eventually_crossLoop_of_span {M : Type z} [AddCommGroup M] [Module k M] (hP : P.Finite)
    (hv : ∀ i, v i 0 ∈ P) (hd : IsEmbeddedDisc σ U h) (hi : h squareCentre = v i 0)
    (hex : ∀ G : MarkedGraph σ P v V, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ L : MarkedGraph σ P v V, IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData)
    (f T : MarkedSpace k σ P v V →ₗ[k] M) {W : Set (MarkedGraph σ P v V)}
    (hW : Submodule.span k (markedMk k '' W) = ⊤)
    (hf : ∀ G ∈ W, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ L : MarkedGraph σ P v V,
      IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData ∧ f (markedMk k L) = T (markedMk k G))
    (G : MarkedGraph σ P v V) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ P v V,
      IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData →
        f (markedMk k L) = T (markedMk k G) := by
  have hex' : ∀ G : MarkedGraph σ P v V, ∃ L : ℝ → MarkedGraph σ P v V, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCrossLoop h τ r y A G.1.toGraphData (L r).1.toGraphData := fun G =>
    have : Nonempty (MarkedGraph σ P v V) := ⟨G⟩
    (hex G).choice
  choose L hL using hex'
  obtain ⟨x, hx, hxG⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1
    (hW.symm ▸ Submodule.mem_top : markedMk k G ∈ Submodule.span k (markedMk k '' W))
  have hmk : ∀ x : MarkedGraph σ P v V →₀ k,
      (markedNull k σ P v V).mkQ x = Finsupp.linearCombination k (markedMk k) x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => rw [map_add, map_add, h, h']
    | single G a =>
      rw [Finsupp.linearCombination_single, markedMk, ← map_smul, Finsupp.smul_single_one]
  have h0 : Finsupp.single G 1 - x ∈ markedNull k σ P v V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hmk x, hxG, markedMk,
      sub_self]
  filter_upwards [eventually_linearCombination_crossLoop_eq_zero hv hd hi hL h0, hL G,
    (eventually_all_finset x.support).2 fun G hG => (hf G (hx hG)).and (hL G)]
    with r h₁ h₂ h₃ L' h'
  rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at h₁
  rw [h'.markedMk_eq hP hv hi h₂, h₁, ← hxG, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun G hG => ?_
  obtain ⟨⟨L₁, h₄, h₅⟩, h₆⟩ := h₃ G hG
  rw [map_smul, map_smul, h₆.markedMk_eq hP hv hi h₄, h₅]

end Marked

end BordismPresentation.StringNets
