/-
Tame graphs and their edges, for the smooth models of marked surfaces.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.LocalForm
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Edge
import Canon.Lemmas.MarkedSurface.Moves.DiagramEdges
import Canon.Lemmas.MarkedSurface.StarRigidity

/-!
# Tame graphs

The graph of a surface with curves, read in the surface extended by a collar, is *tame*: compact,
with finitely many special points, with a local form at each point, and a connected set off the
rim lies in the region off the rim or outside the region.  A tame graph is cut into finitely many
edges, each in the rim or in exactly one curve, and an edge has a chart in which the region is
the upper half plane or everything.

## Main definitions

* `Canon.GraphData.IsTame`: tame graphs.
* `Canon.GraphData.IsAdapted`: charts in which the region is a half plane or everything.

## Main results

* `Canon.isTame_collarGraph`: the graph in the collar extension is tame.
* `Canon.GraphData.IsTame.exists_edges`: the edges.
* `Canon.GraphData.IsTame.exists_adapted_edgeChart`: the adapted chart along an edge.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

namespace GraphData

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {G : GraphData X n}

/-- A graph with the properties that the smoothing uses. -/
structure IsTame (G : GraphData X n) : Prop where
  isCompact_graph : IsCompact G.graph
  isClosed_rim : IsClosed G.rim
  isClosed_curve : ∀ i, IsClosed (G.curve i)
  rim_subset : G.rim ⊆ G.region
  curve_subset : ∀ i, G.curve i ⊆ G.region
  curve_inter_rim : ∀ i, G.curve i ∩ G.rim ⊆ G.marks
  finite_special : G.special.Finite
  exists_localForm : ∀ x ∈ G.graph, ∃ χ dirs D, G.IsLocalForm x χ dirs D
  side : ∀ T : Set X, IsPreconnected T → Disjoint T G.rim →
    T ⊆ G.region \ G.rim ∨ Disjoint T G.region

/-- A chart in which the region is everything, off the rim, or is the closed upper half plane,
with the real axis for its rim. -/
def IsAdapted (G : GraphData X n) (e : OpenPartialHomeomorph X ℂ) : Prop :=
  e.source ⊆ G.region \ G.rim ∨
    ∀ q ∈ e.source, (q ∈ G.region ↔ 0 ≤ (e q).im) ∧ (q ∈ G.rim ↔ (e q).im = 0)

/-- A restriction of an adapted chart is adapted. -/
theorem IsAdapted.restrOpen {e : OpenPartialHomeomorph X ℂ} (he : G.IsAdapted e) {U : Set X}
    (hU : IsOpen U) : G.IsAdapted (e.restrOpen U hU) :=
  he.imp (fun h => inter_subset_left.trans h) fun h q hq => h q hq.1

/-- The chart of a local form is adapted. -/
theorem IsLocalForm.isAdapted {x : X} {χ : OpenPartialHomeomorph X ℂ} {dirs : Finset ℂ}
    {D : Fin n → Finset ℂ} (h : G.IsLocalForm x χ dirs D) : G.IsAdapted χ := by
  by_cases hx : x ∈ G.rim
  · exact Or.inr (h.rim_case hx)
  · exact Or.inl (h.interior_case hx)

/-- A local form stays one after the chart is restricted. -/
theorem IsLocalForm.restrOpen {x : X} {χ : OpenPartialHomeomorph X ℂ} {dirs : Finset ℂ}
    {D : Fin n → Finset ℂ} (h : G.IsLocalForm x χ dirs D) {U : Set X} (hU : IsOpen U)
    (hx : x ∈ U) : G.IsLocalForm x (χ.restrOpen U hU) dirs D where
  mem_source := ⟨h.mem_source, hx⟩
  apply_eq := h.apply_eq
  dirs_nonempty := h.dirs_nonempty
  norm_eq_one := h.norm_eq_one
  subset := h.subset
  graph_iff y hy := h.graph_iff y hy.1
  curve_iff i y hy := h.curve_iff i y hy.1
  interior_case hr := inter_subset_left.trans (h.interior_case hr)
  rim_case hr y hy := h.rim_case hr y hy.1
  inward := h.inward
  opposite := h.opposite
  dirs_eq_of_notMem := h.dirs_eq_of_notMem

omit [TopologicalSpace X] in
/-- The rim is part of the graph. -/
theorem rim_subset_graph (G : GraphData X n) : G.rim ⊆ G.graph := subset_union_left

omit [TopologicalSpace X] in
/-- Each curve is part of the graph. -/
theorem curve_subset_graph (G : GraphData X n) (i : Fin n) : G.curve i ⊆ G.graph :=
  fun _ hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)

namespace IsTame

/-- The edges of a tame graph, each in the domain of a line chart apart from its ends. -/
theorem exists_edges [T2Space X] (hG : G.IsTame) :
    ∃ (k : ℕ) (h : Fin k → ℝ → X),
      (∀ j, ContinuousOn (h j) (Icc 0 1)) ∧ (∀ j, InjOn (h j) (Icc 0 1)) ∧
      ⋃ j, h j '' Icc 0 1 = G.graph ∧
      (∀ j j', j ≠ j' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h j s = h j' t →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      (∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, h j t ∉ G.special) ∧
      ∀ j, ∃ ψ : OpenPartialHomeomorph X ℂ,
        (∀ q ∈ ψ.source, q ∈ G.graph ↔ (ψ q).im = 0) ∧ h j '' Ioo 0 1 ⊆ ψ.source := by
  have hline : ∀ p ∈ G.graph, p ∉ G.special →
      _root_.MarkedSurface.PlanarAt G.graph p {z : ℂ | z.im = 0} := by
    intro p hp hps
    obtain ⟨χ, dirs, D, h⟩ := hG.exists_localForm p hp
    refine ⟨χ, h.mem_source, h.apply_eq,
      (_root_.MarkedSurface.image_inter_source_eq_iff χ).2 fun y hy => ?_⟩
    rw [h.graph_iff y hy, h.dirs_eq_of_notMem hps, mem_star_axis_iff]
    rfl
  have hsimple : _root_.MarkedSurface.IsSimpleDiagram G.special G.graph := by
    refine ⟨⟨hG.isCompact_graph, fun p hp hps => Or.inl (hline p hp hps), fun p hp _ => ?_,
      hG.finite_special.subset inter_subset_right⟩, fun p hc => ?_⟩
    · obtain ⟨χ, dirs, D, h⟩ := hG.exists_localForm p hp
      exact ⟨dirs, h.dirs_nonempty, h.norm_eq_one, Or.inl ⟨χ, h.mem_source, h.apply_eq,
        (_root_.MarkedSurface.image_inter_source_eq_iff χ).2 h.graph_iff⟩⟩
    · obtain ⟨e₂, h₂, h₂0, h₂K⟩ := hc.2.2
      obtain ⟨e₁, h₁, h₁0, h₁K⟩ := hline p hc.1 hc.2.1
      exact _root_.MarkedSurface.not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
  obtain ⟨k, h, h1, h2, h3, h4, h5, h6⟩ := hsimple.exists_edges hG.finite_special
  exact ⟨k, h, h1, h2, h3, h4, h5, fun j => (h6 j).imp fun ψ hψ =>
    ⟨(_root_.MarkedSurface.image_inter_source_eq_iff ψ).1 hψ.1.2, hψ.2⟩⟩

/-- An open edge without special points lies in the rim or in exactly one curve. -/
theorem edge_type (hG : G.IsTame) {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1))
    (hsub : h '' Ioo 0 1 ⊆ G.graph) (hns : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∉ G.special) :
    (h '' Ioo 0 1 ⊆ G.rim ∧ ∀ i, Disjoint (h '' Ioo 0 1) (G.curve i)) ∨
      ∃ i, h '' Ioo 0 1 ⊆ G.curve i ∧ Disjoint (h '' Ioo 0 1) G.rim ∧
        ∀ j, j ≠ i → Disjoint (h '' Ioo 0 1) (G.curve j) := by
  set T := h '' Ioo (0 : ℝ) 1
  have hT : IsPreconnected T := isPreconnected_Ioo.image h (hc.mono Ioo_subset_Icc_self)
  have hTs : ∀ q ∈ T, q ∉ G.special := by
    rintro _ ⟨t, ht, rfl⟩
    exact hns t ht
  have hrc : ∀ i, ∀ q ∈ T, q ∈ G.rim → q ∉ G.curve i := fun i q hq hr hi =>
    hTs q hq ⟨G.rim_subset_graph hr, Or.inl (hG.curve_inter_rim i ⟨hi, hr⟩)⟩
  have hcc : ∀ i j, i ≠ j → ∀ q ∈ T, q ∈ G.curve i → q ∉ G.curve j := fun i j hij q hq hi hj =>
    hTs q hq ⟨G.curve_subset_graph i hi, Or.inr ⟨i, j, hij, hi, hj⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT G.rim (⋃ i, G.curve i) hG.isClosed_rim
      (isClosed_iUnion_of_finite hG.isClosed_curve) hsub
      (eq_empty_iff_forall_notMem.2 fun q ⟨hq, hr, hu⟩ => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        exact hrc i q hq hr hi) with hr | hcv
  · exact Or.inl ⟨hr, fun i => disjoint_left.2 fun q hq => hrc i q hq (hr hq)⟩
  · obtain ⟨q, hq⟩ : T.Nonempty := (nonempty_Ioo.2 zero_lt_one).image h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcv hq)
    have hTi : T ⊆ G.curve i := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT (G.curve i)
          (⋃ j : {j // j ≠ i}, G.curve j.1) (hG.isClosed_curve i)
          (isClosed_iUnion_of_finite fun j => hG.isClosed_curve j.1)
          (fun p hp => by
            obtain ⟨j, hj⟩ := mem_iUnion.1 (hcv hp)
            rcases eq_or_ne j i with rfl | hji
            · exact Or.inl hj
            · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩))
          (eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpi, hu⟩ => by
            obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 hu
            exact hcc i j hji.symm p hp hpi hj) with h' | h'
      · exact h'
      · obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 (h' hq)
        exact absurd hj (hcc i j hji.symm q hq hi)
    exact Or.inr ⟨i, hTi, disjoint_left.2 fun p hp hr => hrc i p hp hr (hTi hp),
      fun j hji => disjoint_left.2 fun p hp => hcc i j hji.symm p hp (hTi hp)⟩

end IsTame

end GraphData

variable {S : Type*} [TopologicalSpace S] {M : Set S} {n : ℕ} {C : Fin n → Set S}

/-- **The graph in the collar extension is tame.** -/
theorem isTame_collarGraph [T2Space S] [CompactSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (hM : M.Finite)
    (hC : ∀ i, _root_.MarkedSurface.IsCurveDiagram M (C i))
    (hline : ∀ i, ∀ p ∈ C i, p ∉ M → _root_.MarkedSurface.PlanarAt (C i) p {z | z.im = 0})
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) : (collarGraph M C).IsTame where
  isCompact_graph := isCompact_collarGraph hC
  isClosed_rim := isClosedEmbedding_collarIncl.isClosedMap _ isClosed_manifoldBoundary
  isClosed_curve := isClosed_collarGraph_curve hC
  rim_subset := image_subset_range _ _
  curve_subset _ := image_subset_range _ _
  curve_inter_rim i p hp := by
    obtain ⟨⟨a, ha, rfl⟩, hb⟩ := hp
    refine incl_mem_image_iff.2 (by_contra fun haM => ?_)
    obtain ⟨e, hae, -, -⟩ := hline i a ha haM
    exact (incl_mem_image_iff.1 hb) (mem_manifoldInterior_two_of_chart e hae)
  finite_special := finite_vertices_collarGraph hM hC hT
  exists_localForm _ hx := exists_isLocalForm_collarGraph h hC hline hT hK hx
  side T hT' hd := by
    refine (IsTopologicalManifoldWithBoundary.subset_or_disjoint_of_isPreconnected hT' hd).imp
      (fun hs p hp => ?_) id
    obtain ⟨a, ha, rfl⟩ := hs hp
    exact ⟨mem_range_self a, fun hb => incl_mem_image_iff.1 hb ha⟩

namespace GraphData

variable {X : Type*} [TopologicalSpace X] {G : GraphData X n}

/-- The two halves of a chart with convex image are preconnected. -/
theorem isPreconnected_half {E : OpenPartialHomeomorph X ℂ} (hE : Convex ℝ E.target) (σ : ℝ) :
    IsPreconnected (E.source ∩ E ⁻¹' {z | 0 < σ * z.im}) := by
  rw [show E.source ∩ E ⁻¹' {z | 0 < σ * z.im} = E.symm '' (E.target ∩ {z | 0 < σ * z.im}) from
    (E.symm_image_target_inter_eq' _).symm]
  exact (hE.inter ((convex_Ioi (0 : ℝ)).linear_preimage (σ • Complex.imLm))).isPreconnected.image
    _ (E.continuousOn_symm.mono inter_subset_left)

/-- **The adapted chart along an edge.**  The chart along an edge can be chosen adapted. -/
theorem IsTame.exists_adapted_edgeChart [T2Space X] (hG : G.IsTame) {h : ℝ → X}
    (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1)) (hsub : h '' Icc 0 1 ⊆ G.graph)
    (hns : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∉ G.special) {ψ : OpenPartialHomeomorph X ℂ}
    (hψ : ∀ q ∈ ψ.source, q ∈ G.graph ↔ (ψ q).im = 0) (hhψ : h '' Ioo 0 1 ⊆ ψ.source)
    {χ₀ χ₁ : OpenPartialHomeomorph X ℂ} {d₀ d₁ : Finset ℂ} {D₀ D₁ : Fin n → Finset ℂ}
    (h₀ : G.IsLocalForm (h 0) χ₀ d₀ D₀) (h₁ : G.IsLocalForm (h 1) χ₁ d₁ D₁) :
    ∃ (α β : ℝ) (E : OpenPartialHomeomorph X ℂ),
      IsEdgeChart G.graph χ₀ χ₁ h α β E ∧ G.IsAdapted E := by
  obtain ⟨α, β, E, hE⟩ :=
    exists_edgeChart h₀.norm_eq_one h₁.norm_eq_one h₀.graph_iff h₁.graph_iff hc hi hsub
      h₀.mem_source h₀.apply_eq h₁.mem_source h₁.apply_eq hψ hhψ
  have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨hE.pos, hE.lt.trans hE.lt_one⟩
  have hαE : h α ∈ E.source := hE.mem_source α ⟨le_rfl, hE.lt.le⟩
  rcases hG.edge_type hc ((image_mono Ioo_subset_Icc_self).trans hsub) hns with
    ⟨hrim, -⟩ | ⟨i, hcurve, hdr, -⟩
  swap
  · -- an edge of a curve
    refine ⟨α, β, E, hE, Or.inl ?_⟩
    have hd : Disjoint E.source G.rim := disjoint_left.2 fun q hq hr =>
      disjoint_left.1 hdr (hE.source_inter ⟨hq, G.rim_subset_graph hr⟩) hr
    have hpc : IsPreconnected E.source := by
      rw [← E.symm_image_target_eq_source]
      exact hE.convex_target.isPreconnected.image _ E.continuousOn_symm
    refine (hG.side _ hpc hd).resolve_right fun hout => ?_
    exact disjoint_left.1 hout hαE (hG.curve_subset i (hcurve (mem_image_of_mem h hαI)))
  -- an edge of the rim
  have haxis : ∀ q ∈ E.source, q ∈ G.rim ↔ (E q).im = 0 := fun q hq =>
    ⟨fun hr => (hE.graph_iff q hq).1 (G.rim_subset_graph hr),
      fun h0 => hrim (hE.source_inter ⟨hq, (hE.graph_iff q hq).2 h0⟩)⟩
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (E.source ∩ E ⁻¹' {z | 0 < σ * z.im} ⊆ G.region \ G.rim ∨
        Disjoint (E.source ∩ E ⁻¹' {z | 0 < σ * z.im}) G.region) := fun σ _ =>
    hG.side _ (isPreconnected_half hE.convex_target σ) (disjoint_left.2 fun q hq hr => by
      have h2 : 0 < σ * (E q).im := hq.2
      rw [(haxis q hq.1).1 hr, mul_zero] at h2
      exact lt_irrefl _ h2)
  -- near `h α` there are points on both sides of the rim
  have hh0 : h 0 ∈ G.rim := by
    have hcl : h 0 ∈ closure (h '' Ioo 0 1) :=
      ((hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).mem_closure_image
        (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    exact hG.isClosed_rim.closure_subset_iff.2 hrim hcl
  have hχα := hE.left α ⟨hαI.1.le, le_rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (χ₀.isOpen_image_of_subset_source (χ₀.open_source.inter E.open_source) inter_subset_left)
    _ (mem_image_of_mem χ₀ ⟨hχα, hαE⟩)
  have hz : (χ₀ (h α)).im = 0 :=
    ((h₀.rim_case hh0) _ hχα).2.1 (hrim (mem_image_of_mem h hαI))
  have hpt : ∀ s : ℝ, |s| < ε → ∃ q ∈ E.source, q ∈ χ₀.source ∧ (χ₀ q).im = s := by
    intro s hs
    obtain ⟨q, hq, hqv⟩ := hball (show χ₀ (h α) + (s : ℂ) * Complex.I ∈ Metric.ball _ ε by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real]
      exact hs)
    exact ⟨q, hq.2, hq.1, by rw [hqv]; simp [hz]⟩
  obtain ⟨p, hpE, hpχ, hpim⟩ := hpt (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  obtain ⟨m, hmE, hmχ, hmim⟩ := hpt (-(ε / 2))
    (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  have hpin : p ∈ G.region \ G.rim :=
    ⟨((h₀.rim_case hh0) p hpχ).1.2 (by rw [hpim]; linarith), fun hr => by
      have := ((h₀.rim_case hh0) p hpχ).2.1 hr
      linarith⟩
  have hmout : m ∉ G.region := fun hr => by
    have := ((h₀.rim_case hh0) m hmχ).1.1 hr
    linarith
  have hm0 : (E m).im ≠ 0 := fun h0 => by
    have := ((h₀.rim_case hh0) m hmχ).2.1 ((haxis m hmE).2 h0)
    linarith
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (E p).im := by
    rcases lt_or_gt_of_ne fun h0 => hpin.2 ((haxis p hpE).2 h0) with hlt | hlt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hupin : E.source ∩ E ⁻¹' {z | 0 < σ * z.im} ⊆ G.region \ G.rim :=
    (hside σ hσ).resolve_right fun hout => disjoint_left.1 hout ⟨hpE, hσp⟩ hpin.1
  have hmσ : σ * (E m).im < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hm0 :
      σ * (E m).im ≠ 0) with hlt | hlt
    · exact hlt
    · exact absurd (hupin ⟨hmE, hlt⟩).1 hmout
  have hdownout : Disjoint (E.source ∩ E ⁻¹' {z | 0 < -σ * z.im}) G.region :=
    (hside (-σ) (by rcases hσ with rfl | rfl <;> norm_num)).resolve_left fun hin =>
      hmout (hin ⟨hmE, show 0 < -σ * (E m).im by linarith⟩).1
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set R := rayChart (one_ne_zero : (1 : ℂ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) hσ0
  have hRim : ∀ q, (R (E q)).im = σ * (E q).im := fun q => by simp [R, rayChart_apply]
  have hconv : Convex ℝ (E.transHomeomorph R.toHomeomorph).target :=
    hE.convex_target.linear_preimage (R.symm : ℂ →L[ℝ] ℂ).toLinearMap
  have hagree : ∀ x, AgreesAffinely E (E.transHomeomorph R.toHomeomorph) x := fun x =>
    ⟨R, 0, Eventually.of_forall fun y => (add_zero _).symm⟩
  refine ⟨α, β, E.transHomeomorph R.toHomeomorph,
    { hE with
      graph_iff := fun q hq => ?_
      convex_target := hconv
      agrees_left := hE.agrees_left.trans (hagree _)
      agrees_right := hE.agrees_right.trans (hagree _) },
    Or.inr fun q hq => ?_⟩
  · show _ ↔ (R (E q)).im = 0
    rw [hE.graph_iff q hq, hRim]
    simp [hσ0]
  · show (_ ↔ 0 ≤ (R (E q)).im) ∧ (_ ↔ (R (E q)).im = 0)
    rw [hRim, haxis q hq]
    refine ⟨⟨fun hr => not_lt.1 fun hlt => ?_, fun hle => ?_⟩, by simp [hσ0]⟩
    · exact disjoint_left.1 hdownout ⟨hq, show 0 < -σ * (E q).im by linarith⟩ hr
    · rcases hle.eq_or_lt with heq | hlt
      · have h0 : (E q).im = 0 := (mul_eq_zero.1 heq.symm).resolve_left hσ0
        exact hG.rim_subset ((haxis q hq).2 h0)
      · exact (hupin ⟨hq, hlt⟩).1

end GraphData

end Canon

end
