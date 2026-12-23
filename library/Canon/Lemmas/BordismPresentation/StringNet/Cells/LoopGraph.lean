import Canon.BordismPresentation.StringNet.Graph
import Canon.BordismPresentation.StringNet.Lines
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse

/-!
# A graph with a loop added

A simple closed piecewise-linear path that misses a graph is added to it as a loop with one
vertex, coloured by the coevaluation: near its start the path consists of two straight legs in a
chart, which gives the star disc of the new vertex.

## Main definitions and results

* `BordismPresentation.StringNets.loopData`: the data of the graph with the loop.
* `BordismPresentation.StringNets.IsFreeLoop`: a simple closed path that misses a graph.
* `BordismPresentation.StringNets.exists_loopGraph`: the graph with the loop.
* `BordismPresentation.StringNets.agreeOutside_loopData`: it agrees with the graph off the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- The data of a graph with a loop along the path `γ` added, coloured `X`, with a vertex at its
start coloured by the coevaluation. -/
noncomputable abbrev loopData (G : GraphData C S) (γ : ℝ → S) (X : C) : GraphData C S where
  numVertices := G.numVertices + 1
  numEdges := G.numEdges + 1
  vertex := Fin.snoc G.vertex (γ 0)
  edge := Fin.snoc G.edge γ
  source := Fin.snoc (fun e => (G.source e).castSucc) (Fin.last _)
  target := Fin.snoc (fun e => (G.target e).castSucc) (Fin.last _)
  colour := Fin.snoc G.colour X
  halfEdges := Fin.snoc (fun v => (G.halfEdges v).map fun a => (a.1.castSucc, a.2))
    [(Fin.last _, true), (Fin.last _, false)]
  vertexColour := Fin.lastCases
    (turnOn (X, true) ≫ eqToHom (by simp [opposite]))
    fun v => G.vertexColour v ≫ eqToHom (by simp [Function.comp_def])

/-- The half-edges of the old edges are unchanged. -/
theorem germ_castSucc (G : GraphData C S) (γ : ℝ → S) (X : C) (a : Fin G.numEdges × Bool) :
    (loopData G γ X).germ (a.1.castSucc, a.2) = G.germ a := by
  funext t
  show Fin.snoc (α := fun _ => ℝ → S) G.edge γ a.1.castSucc _ = G.edge a.1 _
  rw [Fin.snoc_castSucc]

/-- The points of the graph with the loop. -/
theorem support_loopData (G : GraphData C S) (γ : ℝ → S) (X : C) :
    (loopData G γ X).support = G.support ∪ γ '' Icc 0 1 := by
  ext x
  constructor
  · rintro (⟨v, hv⟩ | hx)
    · induction v using Fin.lastCases with
      | last => exact .inr ⟨0, by simp, by simpa using hv⟩
      | cast v => exact .inl (.inl ⟨v, by simpa using hv⟩)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hx
      induction e using Fin.lastCases with
      | last => exact .inr ⟨t, ht, by simpa using he⟩
      | cast e => exact .inl (.inr (mem_iUnion.2 ⟨e, t, ht, by simpa using he⟩))
  · rintro ((⟨v, hv⟩ | hx) | ⟨t, ht, he⟩)
    · exact .inl ⟨v.castSucc, by simpa using hv⟩
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨e.castSucc, t, ht, by simpa using he⟩)
    · exact .inr (mem_iUnion.2 ⟨Fin.last _, t, ht, by simpa using he⟩)

/-- A graph occurs in the graph with the loop, outside every set. -/
theorem occursOutside_self_loopData (G : GraphData C S) (γ : ℝ → S) (X : C) (K : Set S) :
    G.OccursOutside (loopData G γ X) K :=
  ⟨fun e a ha b hb hab h => ⟨e.castSucc, id, by simp, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => by simp⟩,
    fun v _ => ⟨v.castSucc, by simp, by simp [GraphData.ends, Function.comp_def], by simp,
      fun i a ha => ⟨(a.1.castSucc, a.2), by simp [ha], 1, ⟨one_pos, le_rfl⟩, id, rfl,
        strictMonoOn_id, continuousOn_id, mapsTo_id _,
        fun t _ => congrFun (germ_castSucc G γ X a) t⟩⟩⟩

/-- The graph and the graph with the loop agree outside every set that holds the loop. -/
theorem agreeOutside_loopData (G : GraphData C S) (γ : ℝ → S) (X : C) {K : Set S}
    (hK : MapsTo γ (Icc (0 : ℝ) 1) K) : G.AgreeOutside (loopData G γ X) K := by
  refine ⟨occursOutside_self_loopData G γ X K, ?_, ?_⟩
  · refine Fin.lastCases (fun a ha b hb hab h => ?_) fun e a ha b hb hab h => ?_
    · exact absurd (hK ha) (by simpa using h a (left_mem_Icc.2 hab.le))
    · exact ⟨e, id, by simp, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => by simp⟩
  · refine Fin.lastCases (fun h => ?_) fun v _ => ?_
    · exact absurd (hK (left_mem_Icc.2 zero_le_one)) (by simpa using h)
    · refine ⟨v, by simp, by simp [GraphData.ends, Function.comp_def], by simp, fun i a ha => ?_⟩
      simp only [Fin.snoc_castSucc, List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _,
        fun t _ => (congrFun (germ_castSucc G γ X a) t).symm⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- A simple closed piecewise-linear path in `U` that misses the graph. -/
structure IsFreeLoop (U : Set S) (G : GraphData C S) (γ : ℝ → S) : Prop where
  isPLPath : IsPLPath γ
  closed : γ 1 = γ 0
  injOn : InjOn γ (Ico 0 1)
  mapsTo : MapsTo γ (Icc 0 1) (U \ G.support)

omit [PivotalCategoryB C] in
/-- A free loop does not come back to its start. -/
theorem IsFreeLoop.ne_start {G : GraphData C S} {γ : ℝ → S} (hγ : IsFreeLoop U G γ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ≠ γ 0 :=
  fun e => ht.1.ne' (hγ.injOn ⟨ht.1.le, ht.2⟩ ⟨le_rfl, one_pos⟩ e)

omit [PivotalCategoryB C] in
/-- The vertices and the edges of a graph are on it. -/
theorem IsFreeLoop.notMem {G : GraphData C S} {γ : ℝ → S} (hγ : IsFreeLoop U G γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ v, G.vertex v ≠ γ t) ∧ ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, G.edge e s ≠ γ t :=
  ⟨fun v h => (hγ.mapsTo ht).2 (.inl ⟨v, h⟩), fun e _ hs h =>
    (hγ.mapsTo ht).2 (.inr (mem_iUnion.2 ⟨e, h ▸ mem_image_of_mem _ hs⟩))⟩

variable [T2Space S]

/-- **The two legs of a loop at its start.** -/
theorem IsFreeLoop.exists_legs (hU : IsOpen U) {G : ColouredGraph C σ U} {γ : ℝ → S}
    (hγ : IsFreeLoop U G.toGraphData γ) (X : C) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ (loopData G.toGraphData γ X).IsStar g unitSquare
      (Fin.last _) squareCentre ((List.range 2).map fun i => bottomPoint 2 i) := by
  set m := squareCentre with hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨g, hgc, -, -, hdisc⟩ := exists_chartDisc (σ := σ)
    ((hU.sdiff (isClosed_support G)).mem_nhds (hγ.mapsTo h0)) isCompact_unitSquare m
  have hg : IsEmbeddedDisc σ (U \ G.support) g :=
    hdisc (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _)
  have hmo : m ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
  obtain ⟨ε₁, hε₁, w₁, hw₁⟩ := exists_straight_path hg hγ.isPLPath (t := 0) (d := 1)
    (by simp) hmo hgc.symm
  obtain ⟨ε₂, hε₂, w₂, hw₂⟩ := exists_straight_path hg hγ.isPLPath (t := 1) (d := -1)
    (by simp) hmo (hγ.closed.trans hgc.symm)
  simp only [zero_add, mul_one] at hw₁
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at hw₂
  obtain ⟨ε, hε, hεe, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ ε ≤ 1 / 3 :=
    ⟨min (min ε₁ ε₂) (1 / 3), lt_min (lt_min hε₁.1 hε₂.1) (by norm_num),
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩,
      min_le_right _ _⟩
  have H₁ : ∀ x ∈ Icc (0 : ℝ) ε, m + x • w₁ ∈ unitSquare ∧ γ x = g (m + x • w₁) := fun x hx =>
    ⟨openUnitSquare_subset (hw₁ x ⟨hx.1, hx.2.trans hεe.1⟩).1,
      (hw₁ x ⟨hx.1, hx.2.trans hεe.1⟩).2⟩
  have H₂ : ∀ x ∈ Icc (0 : ℝ) ε, m + x • w₂ ∈ unitSquare ∧ γ (1 - x) = g (m + x • w₂) :=
    fun x hx => ⟨openUnitSquare_subset (hw₂ x ⟨hx.1, hx.2.trans hεe.2⟩).1,
      (hw₂ x ⟨hx.1, hx.2.trans hεe.2⟩).2⟩
  have hεI : ε ∈ Icc (0 : ℝ) ε := right_mem_Icc.2 hε.le
  have hne₁ : w₁ ≠ 0 := fun e => hγ.ne_start ⟨hε, by linarith⟩
    (by rw [(H₁ ε hεI).2, e, smul_zero, add_zero, hgc])
  have hne₂ : w₂ ≠ 0 := fun e => hγ.ne_start (t := 1 - ε) ⟨by linarith, by linarith⟩
    (by rw [(H₂ ε hεI).2, e, smul_zero, add_zero, hgc])
  have hray : ¬ SameRay ℝ w₁ w₂ := by
    intro hs
    obtain ⟨c, hc, hce⟩ := hs.exists_pos_left hne₁ hne₂
    set x := min ε (ε / c)
    have hx : 0 < x := lt_min hε (div_pos hε hc)
    have hxc : x * c ≤ ε := (le_div_iff₀ hc).1 (min_le_right _ _)
    have hxε : x ≤ ε := min_le_left _ _
    have hxc0 : 0 < x * c := mul_pos hx hc
    have h12 : γ (1 - x) = γ (x * c) := by
      rw [(H₂ x ⟨hx.le, hxε⟩).2, (H₁ _ ⟨hxc0.le, hxc⟩).2, ← hce, smul_smul]
    have := hγ.injOn ⟨by linarith, by linarith⟩ ⟨hxc0.le, by linarith⟩ h12
    linarith
  -- a small round piece which meets the loop in the two legs only
  set K := γ '' Icc ε (1 - ε)
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1
  have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (hγc.mono (Icc_subset_Icc hε.le (by linarith)))).isClosed
  have hmK : g m ∉ K := by
    rintro ⟨t, ht, e⟩
    exact hγ.ne_start ⟨hε.trans_le ht.1, by linarith [ht.2]⟩ (e.trans hgc)
  obtain ⟨r₀, hr₀, hball⟩ : ∃ r₀ > 0, Metric.closedBall m r₀ ⊆ openUnitSquare ∩ g ⁻¹' Kᶜ := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      (isOpen_openUnitSquare.mem_nhds hmo) ?_)
    exact ((continuousOn_disc hg).continuousAt (mem_interior_iff_mem_nhds.1
      squareCentre_mem_interior)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds hmK)
  have hn₁ := norm_pos_iff.2 hne₁
  have hn₂ := norm_pos_iff.2 hne₂
  obtain ⟨r, hr, hrr, hr₁, hr₂⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ ε * ‖w₁‖ ∧ r ≤ ε * ‖w₂‖ :=
    ⟨min r₀ (min (ε * ‖w₁‖) (ε * ‖w₂‖)), lt_min hr₀ (lt_min (by positivity) (by positivity)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set Q := Metric.closedBall m r with hQdef
  have hQK : Q ⊆ openUnitSquare ∩ g ⁻¹' Kᶜ := (Metric.closedBall_subset_closedBall hrr).trans hball
  have hQ : IsPiece Q := ⟨Metric.isClosed_closedBall, convex_closedBall _ _,
    fun z hz => openUnitSquare_subset (hQK hz).1⟩
  set x₁ := r / ‖w₁‖ with hx₁
  set x₂ := r / ‖w₂‖ with hx₂
  have hx₁I : x₁ ∈ Ioc (0 : ℝ) ε := ⟨div_pos hr hn₁, (div_le_iff₀ hn₁).2 hr₁⟩
  have hx₂I : x₂ ∈ Ioc (0 : ℝ) ε := ⟨div_pos hr hn₂, (div_le_iff₀ hn₂).2 hr₂⟩
  have hfr : ∀ z ∈ [m + x₁ • w₁, m + x₂ • w₂], z ∈ frontier Q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hQdef,
      frontier_closedBall m hr.ne', mem_sphere_iff_norm]
    rintro z (rfl | rfl) <;>
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)] <;>
      simp [hx₁, hx₂, hn₁.ne', hn₂.ne']
  have hnd : [m + x₁ • w₁, m + x₂ • w₂].Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true, add_right_inj]
    intro e
    exact hray ((SameRay.sameRay_pos_smul_right w₁ hx₁I.1).trans
      (e ▸ SameRay.sameRay_pos_smul_left w₂ hx₂I.1) fun h =>
        absurd ((smul_eq_zero.1 h).resolve_left hx₁I.1.ne') hne₁)
  have hmem : ∀ {x : ℝ} {w : ℂ}, 0 ≤ x → m + x • w ∈ Q → w ≠ 0 → x ≤ r / ‖w‖ :=
    fun {x w} hx hxQ hw => by
      rw [hQdef, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hx] at hxQ
      exact (le_div_iff₀ (norm_pos_iff.2 hw)).2 hxQ
  have hseg : ∀ {x y : ℝ} {w : ℂ}, 0 ≤ x → x ≤ y → 0 < y →
      m + x • w ∈ segment ℝ m (m + y • w) := fun {x y w} hx hxy hy => by
    rw [segment_eq_image']
    refine ⟨x / y, ⟨div_nonneg hx hy.le, (div_le_one hy).2 hxy⟩, ?_⟩
    show m + (x / y) • (m + y • w - m) = m + x • w
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hy.ne']
  have hstar : (loopData G.toGraphData γ X).IsStar g Q (Fin.last _) m
      [m + x₁ • w₁, m + x₂ • w₂] := by
    refine ⟨Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr), hfr, by simp,
      by simp [hgc], fun i a z hi hz => ?_, Fin.lastCases (fun _ => rfl) fun v hv => ?_,
      Fin.lastCases (fun t ht he => ?_) fun e t ht he => ?_⟩
    · simp only [Fin.snoc_last] at hi
      match i with
      | 0 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        have hI : MapsTo (fun t => x₁ * t) (Icc 0 1) (Icc 0 ε) := fun t ht =>
          ⟨mul_nonneg hx₁I.1.le ht.1,
            (mul_le_of_le_one_right hx₁I.1.le ht.2).trans hx₁I.2⟩
        refine ⟨fun t => x₁ * t, mul_zero _,
          (strictMono_mul_left_of_pos hx₁I.1).strictMonoOn _, by fun_prop,
          fun t ht => ⟨(hI ht).1, (hI ht).2.trans (by linarith)⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, Fin.snoc_last, cond_true]
        rw [(H₁ _ (hI ht)).2]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
      | 1 =>
        obtain rfl := Option.some.inj hi
        obtain rfl := Option.some.inj hz
        have hI : MapsTo (fun t => x₂ * t) (Icc 0 1) (Icc 0 ε) := fun t ht =>
          ⟨mul_nonneg hx₂I.1.le ht.1,
            (mul_le_of_le_one_right hx₂I.1.le ht.2).trans hx₂I.2⟩
        refine ⟨fun t => x₂ * t, mul_zero _,
          (strictMono_mul_left_of_pos hx₂I.1).strictMonoOn _, by fun_prop,
          fun t ht => ⟨(hI ht).1, (hI ht).2.trans (by linarith)⟩, fun t ht => ?_⟩
        simp only [GraphData.germ, Fin.snoc_last, cond_false]
        rw [(H₂ _ (hI ht)).2]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
      | n + 2 => simp at hz
    · obtain ⟨z, hz, hzv⟩ := hv
      simp only [Fin.snoc_castSucc] at hzv
      exact absurd (.inl ⟨v, hzv.symm⟩) (hg.mapsTo (hQ.subset hz)).2
    · simp only [Fin.snoc_last] at he ⊢
      obtain ⟨z, hz, hzt⟩ := he
      rcases le_or_gt t ε with hte | hte
      · obtain rfl := hg.injOn (hQ.subset hz) (H₁ t ⟨ht.1, hte⟩).1
          (hzt.trans (H₁ t ⟨ht.1, hte⟩).2)
        exact ⟨m + x₁ • w₁, by simp, _, hseg ht.1 (hmem ht.1 hz hne₁) hx₁I.1, hzt⟩
      rcases le_or_gt (1 - ε) t with hte' | hte'
      · have hu : (1 - t) ∈ Icc (0 : ℝ) ε := ⟨by linarith [ht.2], by linarith⟩
        have e := (H₂ _ hu).2
        rw [sub_sub_cancel] at e
        obtain rfl := hg.injOn (hQ.subset hz) (H₂ _ hu).1 (hzt.trans e)
        exact ⟨m + x₂ • w₂, by simp, _, hseg hu.1 (hmem hu.1 hz hne₂) hx₂I.1, hzt⟩
      exact absurd ⟨t, ⟨hte.le, hte'.le⟩, hzt.symm⟩ (hQK hz).2
    · obtain ⟨z, hz, hzt⟩ := he
      simp only [Fin.snoc_castSucc] at hzt
      exact absurd (.inr (mem_iUnion.2 ⟨e, t, ht, hzt.symm⟩)) (hg.mapsTo (hQ.subset hz)).2
  obtain ⟨g', hg', hs'⟩ := exists_isStar_disc hg hQ hstar hnd (by simp [IsCcwList])
  exact ⟨g', hg'.mono sdiff_subset, by simpa using hs'⟩

/-- **The graph with a free loop added.** -/
theorem exists_loopGraph (hU : IsOpen U) (G : ColouredGraph C σ U) {γ : ℝ → S}
    (hγ : IsFreeLoop U G.toGraphData γ) (X : C) :
    ∃ L : ColouredGraph C σ U, L.toGraphData = loopData G.toGraphData γ X := by
  have hcl : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1)).isClosed
  -- the old stars keep away from the loop
  obtain ⟨G₁, hG₁⟩ := exists_graph_inter G hcl.isOpen_compl fun x hx ⟨t, ht, e⟩ =>
    (hγ.mapsTo ht).2 (e.symm ▸ hx)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨{ toGraphData := loopData G.toGraphData γ X
            vertex_injective := ?_
            vertex_mem := Fin.lastCases (by simpa using (hγ.mapsTo h0).1)
              fun v => by simpa using G.vertex_mem v
            isPLPath := Fin.lastCases (by simpa using hγ.isPLPath)
              fun e => by simpa using G.isPLPath e
            edge_zero := Fin.lastCases (by simp) fun e => by simpa using G.edge_zero e
            edge_one := Fin.lastCases (by simpa using hγ.closed)
              fun e => by simpa using G.edge_one e
            edge_injOn := Fin.lastCases (by simpa using hγ.injOn.mono Ioo_subset_Ico_self)
              fun e => by simpa using G.edge_injOn e
            edge_mem := ?_
            edge_disjoint := ?_
            nodup_halfEdges := ?_
            mem_halfEdges := ?_
            star := ?_ }, rfl⟩
  · refine Fin.snoc_injective_iff.2 ⟨G.vertex_injective, ?_⟩
    rintro ⟨v, hv⟩
    exact (hγ.notMem h0).1 v hv
  · refine Fin.lastCases (fun t ht => ?_) fun e t ht => ?_
    · have hI := Ioo_subset_Icc_self ht
      simp only [Fin.snoc_last, Fin.range_snoc, Set.mem_sdiff, mem_insert_iff, mem_range, not_or,
        not_exists]
      exact ⟨(hγ.mapsTo hI).1, hγ.ne_start ht, fun v => (hγ.notMem hI).1 v⟩
    · simp only [Fin.snoc_castSucc, Fin.range_snoc, Set.mem_sdiff, mem_insert_iff, not_or]
      exact ⟨(G.edge_mem e t ht).1, (hγ.notMem h0).2 e t (Ioo_subset_Icc_self ht),
        (G.edge_mem e t ht).2⟩
  · refine Fin.lastCases (Fin.lastCases (fun h => absurd rfl h) fun e _ t ht t' ht' => ?_)
      fun e => Fin.lastCases (fun _ t ht t' ht' => ?_) fun e' h t ht t' ht' => ?_
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact Ne.symm ((hγ.notMem (Ioo_subset_Icc_self ht)).2 e t' (Ioo_subset_Icc_self ht'))
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (hγ.notMem (Ioo_subset_Icc_self ht')).2 e t (Ioo_subset_Icc_self ht)
    · simp only [Fin.snoc_castSucc]
      exact G.edge_disjoint e e' (fun h' => h (congrArg Fin.castSucc h')) t ht t' ht'
  · refine Fin.lastCases ?_ fun v => ?_
    · simp
    · simp only [Fin.snoc_castSucc]
      exact (G.nodup_halfEdges v).map fun a b h =>
        Prod.ext (Fin.castSucc_injective _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · refine Fin.lastCases ?_ fun v => ?_ <;> rintro ⟨e, b⟩
    · induction e using Fin.lastCases <;> cases b <;> simp [Fin.castSucc_ne_last]
    · induction e using Fin.lastCases with
      | last => cases b <;> simp [(Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last]
      | cast e =>
        have := G.mem_halfEdges v (e, b)
        cases b <;> simpa using this
  · refine Fin.lastCases ?_ fun v => ?_
    · obtain ⟨g, hg, hs⟩ := hγ.exists_legs hU X
      refine ⟨g, hg, ?_⟩
      rw [show ((loopData G.toGraphData γ X).halfEdges (Fin.last _)).length = 2 by simp]
      exact hs
    · obtain ⟨f, hf, hm, hfr, hlen, hv, hlegs, huniq, hedge⟩ := (hG₁ ▸ G₁.star :
          ∀ v : Fin G.numVertices, ∃ h : ℂ → S, IsEmbeddedDisc σ (U ∩ (γ '' Icc 0 1)ᶜ) h ∧
            G.IsStar h unitSquare v ⟨1 / 2, 1 / 2⟩
              ((List.range (G.halfEdges v).length).map fun i =>
                ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩)) v
      refine ⟨f, hf.mono inter_subset_left, ?_⟩
      have hl : ((loopData G.toGraphData γ X).halfEdges v.castSucc).length =
          (G.halfEdges v).length := by simp
      rw [hl]
      refine ⟨hm, hfr, by simp, by simpa using hv, fun i a z hi hz => ?_,
        Fin.lastCases (fun hw => ?_) fun w hw => ?_,
        Fin.lastCases (fun t ht he => ?_) fun e t ht he => ?_⟩
      · simp only [Fin.snoc_castSucc, List.getElem?_map, Option.map_eq_some_iff] at hi
        obtain ⟨b, hb, rfl⟩ := hi
        rw [germ_castSucc]
        exact hlegs i b z hb hz
      · obtain ⟨z, hz, hzw⟩ := hw
        simp only [Fin.snoc_last] at hzw
        exact absurd ⟨0, h0, hzw.symm⟩ (hf.mapsTo hz).2
      · simp only [Fin.snoc_castSucc] at hw
        rw [huniq w hw]
      · obtain ⟨z, hz, hzw⟩ := he
        simp only [Fin.snoc_last] at hzw
        exact absurd ⟨t, ht, hzw.symm⟩ (hf.mapsTo hz).2
      · simp only [Fin.snoc_castSucc] at he ⊢
        exact hedge e t ht he

end BordismPresentation.StringNets
