/-
Coordinates along a rectangle that are static at the four vertices.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.FibreInverse
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFrameExists
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoordinates

/-!
# Static coordinates along a rectangle

A map of the strip that is smooth off the punctures `0` and `(0, h)`, converges at the four
vertices and has its edges in four sets that charts flatten has coordinates `z ↦ F (p, z)` near
its values: the chart values with weights, followed by a frame.  Near a vertex they are a linear
image of the chart there that depends on one variable only, they are real on the four sets over
the edges, and at the upper end the linear image is prescribed.

## Main definitions

* `FloerAnalysis.rectangleEndRegion`, `FloerAnalysis.rectangleEndVariable`: the regions near the
  vertices and the variables there.
* `FloerAnalysis.IsRectangleData`: the map, the charts at the vertices and the four sets.
* `FloerAnalysis.IsRectangleCoordinates`: the properties of the coordinates.
* `FloerAnalysis.rectangleComponent`, `FloerAnalysis.rectangleProjection`,
  `FloerAnalysis.rectangleEdgeSubspace`: one component, the projection to it and the vectors
  compatible with an edge.

## Main results

* `FloerAnalysis.IsRectangleData.exists_coordinates`: coordinates, prescribed at the upper end.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- The regions near the vertices: the low band, the parts of `Ω` within `ε` of the punctures, the
high band. -/
def rectangleEndRegion (h : ℝ) (Ω : Set (ℝ × ℝ)) (R δ ε : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![Ioo (-δ) (1 + δ) ×ˢ Iio (-R), Ω ∩ ball 0 ε, Ω ∩ ball (0, h) ε, Ioo (-δ) (1 + δ) ×ˢ Ioi R]

/-- The variable of static coordinates near a vertex: `κ` of the position relative to the
puncture, else the abscissa. -/
def rectangleEndVariable (h : ℝ) (κ : ℝ × ℝ → ℝ) : Fin 4 → ℝ × ℝ → ℝ :=
  ![Prod.fst, κ, fun p => κ (p + (0, -h)), Prod.fst]

/-- The regions near the vertices are open. -/
theorem isOpen_rectangleEndRegion (h : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (R δ ε : ℝ)
    (k : Fin 4) : IsOpen (rectangleEndRegion h Ω R δ ε k) := by
  fin_cases k
  exacts [isOpen_Ioo.prod isOpen_Iio, hΩ.inter isOpen_ball, hΩ.inter isOpen_ball,
    isOpen_Ioo.prod isOpen_Ioi]

/-- A point of the rectangle, moved down by `h`, is a point of the triangle. -/
theorem add_neg_mem_triangleStrip {h : ℝ} {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    p + (0, -h) ∈ triangleStrip := by
  refine ⟨⟨by simpa using hp.1.1, mem_univ _⟩, fun e => hp.2 (Or.inr ?_)⟩
  rw [mem_singleton_iff] at e ⊢
  have := congrArg (fun q : ℝ × ℝ => q + (0, h)) e
  simpa [add_assoc, Prod.mk_zero_zero] using this

/-- A point of the rectangle is a point of the triangle. -/
theorem mem_triangleStrip_of_mem_rectangleStrip {h : ℝ} {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    p ∈ triangleStrip :=
  ⟨hp.1, fun e => hp.2 (Or.inl e)⟩

/-- The strip without the punctures is open in the strip. -/
theorem isOpen_compl_punctures (h : ℝ) : IsOpen ({0, (0, h)} : Set (ℝ × ℝ))ᶜ :=
  (((finite_singleton _).insert _).isClosed).isOpen_compl

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map `g` of the strip, with charts `e` at its four vertices `vert` that flatten the four
sets `T` there to the subspaces `S`, of dimension at least `d`. -/
structure IsRectangleData (h : ℝ) (T : Fin 4 → Set X) (vert : Fin 4 → X) (g : ℝ × ℝ → X)
    (e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ))
    (S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)) : Prop where
  height_pos : 0 < h
  continuousOn : ContinuousOn g strip
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g (rectangleStrip h)
  map_zero : g 0 = vert 1
  map_height : g (0, h) = vert 2
  mem_edge : ∀ a, ∀ p ∈ rectangleOpenEdge h a, g p ∈ T a
  tendsto_bottom : ∀ U ∈ 𝓝 (vert 0), ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U
  tendsto_top : ∀ U ∈ 𝓝 (vert 3), ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U
  smooth_charts : GLUA.AreSmoothCharts e
  mem_source : ∀ k, vert k ∈ (e k).source
  chart_zero : ∀ k, e k (vert k) = 0
  flattened : ∀ a, GLUB.IsFlattened (d := d) (T a)
  chart_edge : ∀ k, ∀ a ∈ rectangleVertexEdges k, ∀ z ∈ (e k).source, z ∈ T a ↔ e k z ∈ S k a
  le_finrank : ∀ k, ∀ a ∈ rectangleVertexEdges k, d ≤ Module.finrank ℝ (S k a)
  disjoint_first : Disjoint (S 1 1) (S 1 2)
  disjoint_second : Disjoint (S 2 2) (S 2 3)

/-- Coordinates `F` on the open set `O` along `g`: near the vertex `k` the linear image `Γ k` of
the chart `e k`, depending on one variable only, and real on the sets `T` over the edges. -/
structure IsRectangleCoordinates (h : ℝ) (T : Fin 4 → Set X) (g : ℝ × ℝ → X)
    (e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (κ : ℝ × ℝ → ℝ)
    (Γ : Fin 4 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (F : (ℝ × ℝ) × X → Fin d → ℂ)
    (O : Set ((ℝ × ℝ) × X)) (R δ ε : ℝ) : Prop where
  one_le_time : 1 ≤ R
  height_lt_time : h < R
  delta_pos : 0 < δ
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  eps_le_height : ε ≤ h / 4
  isOpen_domain : IsOpen Ω
  subset_domain : rectangleStrip h ⊆ Ω
  abscissa : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O
  graph : ∀ p ∈ rectangleStrip h, (p, g p) ∈ O ∧ Function.Bijective (GLUA.sliceDeriv F (p, g p))
  mem_end : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ z : X, (p, z) ∈ O ↔ z ∈ (e k).source
  value_end : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ z ∈ (e k).source,
    F (p, z) = Γ k p (e k z)
  continuousOn_end : ∀ k, ContinuousOn (Γ k) (rectangleEndRegion h Ω R δ ε k)
  injective_end : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, Function.Injective (Γ k p)
  static_end : ∀ k, ∀ p ∈ rectangleEndRegion h Ω R δ ε k, ∀ q ∈ rectangleEndRegion h Ω R δ ε k,
    rectangleEndVariable h κ k p = rectangleEndVariable h κ k q → Γ k p = Γ k q
  edge_mem : ∀ a, ∀ p ∈ rectangleOpenEdge h a, ∀ z : X, (p, z) ∈ O → z ∈ T a →
    F (p, z) ∈ realVectors d
  edge_end : ∀ k a, ∀ p ∈ rectangleOpenEdge h a ∩ rectangleEndRegion h Ω R δ ε k,
    ∀ z ∈ (e k).source, z ∈ T a ↔ Γ k p (e k z) ∈ realVectors d

variable {ι : Type} [Fintype ι]

open Classical in
/-- The inclusion of the component of the chart at the vertex `k`. -/
def rectangleComponent (k : Fin 4) :
    (Fin d → ℂ) →L[ℝ] (ι ⊕ Fin 4 → Fin d → ℂ) :=
  ContinuousLinearMap.single ℝ (fun _ : ι ⊕ Fin 4 => Fin d → ℂ) (Sum.inr k)

/-- The projection to the component of the chart at the vertex `k`. -/
def rectangleProjection (k : Fin 4) :
    (ι ⊕ Fin 4 → Fin d → ℂ) →L[ℝ] (ι ⊕ Fin 4 → Fin d → ℂ) :=
  (rectangleComponent k).comp (ContinuousLinearMap.proj (Sum.inr k))

/-- The vectors whose components lie in `S a`, for the charts that count on the edge `a`. -/
def rectangleEdgeSubspace (h : ℝ) (w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ)
    (S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ)) (a : Fin 4) :
    Submodule ℝ (ι ⊕ Fin 4 → Fin d → ℂ) :=
  ⨅ i, ⨅ (_ : ∃ p ∈ rectangleClosedEdge h a, w i p ≠ 0), (S a i).comap (LinearMap.proj i)

omit [Fintype ι] in
/-- Membership in the vectors compatible with an edge. -/
theorem mem_rectangleEdgeSubspace {h : ℝ} {w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ}
    {S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ)} {a : Fin 4}
    {η : ι ⊕ Fin 4 → Fin d → ℂ} :
    η ∈ rectangleEdgeSubspace h w S a ↔
      ∀ i, (∃ p ∈ rectangleClosedEdge h a, w i p ≠ 0) → η i ∈ S a i := by
  simp [rectangleEdgeSubspace, Submodule.mem_iInf]

omit [Fintype ι] in
/-- A component is fixed by its projection. -/
theorem rectangleProjection_component (k : Fin 4) (u : Fin d → ℂ) :
    rectangleProjection (ι := ι) k (rectangleComponent k u) = rectangleComponent k u := by
  classical
  simp [rectangleProjection, rectangleComponent]

omit [Fintype ι] in
/-- A fixed vector of a projection is its component. -/
theorem eq_rectangleComponent {k : Fin 4} {η : ι ⊕ Fin 4 → Fin d → ℂ}
    (h : rectangleProjection k η = η) : η = rectangleComponent k (η (Sum.inr k)) := by
  simpa [rectangleProjection] using h.symm

omit [Fintype ι] in
/-- A component vector lies in the subspace of an edge when its value lies in that of its chart. -/
theorem component_mem_rectangleEdgeSubspace {h : ℝ} {w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ}
    {S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ)} {a k : Fin 4} {u : Fin d → ℂ}
    (hu : u ∈ S a (Sum.inr k)) : rectangleComponent k u ∈ rectangleEdgeSubspace h w S a := by
  classical
  refine mem_rectangleEdgeSubspace.2 fun i _ => ?_
  rcases eq_or_ne i (Sum.inr k) with rfl | hi
  · simpa [rectangleComponent] using hu
  · simp [rectangleComponent, Pi.single_eq_of_ne hi]

/-- An open edge meets the region of a vertex only at one of the two edges there. -/
theorem mem_rectangleVertexEdges_of_region {h R δ ε : ℝ} {Ω : Set (ℝ × ℝ)} (hR : h < R)
    (hh : 0 < h) (hε : ε ≤ 1 / 2) (hεh : ε ≤ h / 4) {k a : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ rectangleOpenEdge h a) (hk : p ∈ rectangleEndRegion h Ω R δ ε k) :
    a ∈ rectangleVertexEdges k := by
  obtain ⟨s, t⟩ := p
  fin_cases k <;> fin_cases a <;>
    simp [rectangleOpenEdge, rectangleEndRegion, rectangleVertexEdges, Prod.dist_eq,
      Prod.norm_def, Real.dist_eq] at hp hk ⊢ <;> grind

namespace IsRectangleAtlas

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {h : ℝ} {T : Fin 4 → Set X} {g : ℝ × ℝ → X}
  {c : ι ⊕ Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)} {w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ}
  {C : ι ⊕ Fin 4 → Set (ℝ × ℝ)} {S : Fin 4 → ι ⊕ Fin 4 → Submodule ℝ (Fin d → ℂ)}
  {R ε : ℝ} (H : IsRectangleAtlas h T g c w C S R ε)
include H

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a vertex the field of idempotents is the projection to the component there. -/
theorem tangentProjector_eq {k : Fin 4} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hk : p ∈ rectangleRegion h R ε k) :
    GLUA.tangentProjector c w g p = rectangleProjection k := by
  classical
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [GLUA.tangentProjector_single (H.region k p hk).1 (fun i hi => H.weight_eq_zero hk hi)
    (H.graph_mem _ p ⟨((H.region k p hk).2 _).2 rfl, hp⟩)]
  simp [rectangleProjection, rectangleComponent]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field of idempotents is smooth on the whole strip. -/
theorem contDiffOn_tangentProjector (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g
    (rectangleStrip h)) : ContDiffOn ℝ ∞ (GLUA.tangentProjector c w g) strip := by
  have hoff := GLUA.contDiffOn_tangentProjector_of_subset H.smooth_charts H.tsupport_subset
    H.graph_mem H.sum_eq_one H.isClosed_support H.contDiff_weight (sdiff_subset) hg
  intro p hp
  by_cases hpm : p ∈ rectangleStrip h
  · exact (hoff p hpm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_compl_punctures h).mem_nhds hpm.2)))
  · obtain ⟨k, hk⟩ : ∃ k, rectangleRegion h R ε k ∈ 𝓝 p := by
      rcases not_not.1 (fun e => hpm ⟨hp, e⟩) with e | e
      · exact ⟨1, by rw [e]; exact closedBall_mem_nhds _ H.eps_pos⟩
      · exact ⟨2, by rw [mem_singleton_iff.1 e]; exact closedBall_mem_nhds _ H.eps_pos⟩
    refine (contDiffWithinAt_const (c := rectangleProjection (d := d) (ι := ι) k))
      |>.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds hk, self_mem_nhdsWithin] with q hq hqs
    exact H.tangentProjector_eq hqs hq

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field of idempotents preserves the vectors compatible with an edge. -/
theorem mapsTo_edgeSubspace (hgT : ∀ a, ∀ p ∈ rectangleClosedEdge h a, g p ∈ T a) (a : Fin 4)
    {p : ℝ × ℝ} (hp : p ∈ rectangleClosedEdge h a) :
    MapsTo (GLUA.tangentProjector c w g p) (rectangleEdgeSubspace h w S a)
      (rectangleEdgeSubspace h w S a) := by
  intro η hη
  refine mem_rectangleEdgeSubspace.2 fun i _ => ?_
  rcases eq_or_ne (w i p) 0 with h0 | h0
  · simp [GLUA.tangentProjector_apply, h0]
  · exact GLUA.mapsTo_tangentProjector H.smooth_charts H.tsupport_subset H.graph_mem
      (rectangleClosedEdge_subset a hp) (hgT a p hp) (fun j hj => H.flattened j a p hp hj)
      (fun j hj => mem_rectangleEdgeSubspace.1 hη j ⟨p, hp, hj⟩) i h0

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The chart of a vertex counts on the two edges there. -/
theorem exists_weight_ne_zero (hh : 0 < h) {k a : Fin 4} (ha : a ∈ rectangleVertexEdges k) :
    ∃ p ∈ rectangleClosedEdge h a, w (Sum.inr k) p ≠ 0 := by
  have hpt : ∀ p ∈ rectangleClosedEdge h a, p ∈ rectangleRegion h R ε k →
      ∃ p ∈ rectangleClosedEdge h a, w (Sum.inr k) p ≠ 0 := fun p hp hk =>
    ⟨p, hp, by rw [(H.region k p hk).1]; exact one_ne_zero⟩
  have hR := H.height_lt_time
  have hε := H.eps_pos.le
  fin_cases k <;> fin_cases a <;> simp [rectangleVertexEdges] at ha
  · exact hpt (1, -R) (by simp [rectangleClosedEdge]) (by simp [rectangleRegion])
  · exact hpt (0, -R) (by simp [rectangleClosedEdge]; linarith) (by simp [rectangleRegion])
  · exact hpt 0 (by simp [rectangleClosedEdge]) (by simp [rectangleRegion, hε])
  · exact hpt 0 (by simp [rectangleClosedEdge, hh.le]) (by simp [rectangleRegion, hε])
  · exact hpt (0, h) (by simp [rectangleClosedEdge, hh.le]) (by simp [rectangleRegion, hε])
  · exact hpt (0, h) (by simp [rectangleClosedEdge]) (by simp [rectangleRegion, hε])
  · exact hpt (1, R) (by simp [rectangleClosedEdge]) (by simp [rectangleRegion])
  · exact hpt (0, R) (by simp [rectangleClosedEdge]; linarith) (by simp [rectangleRegion])

open Classical in
/-- **Coordinates from a frame.**  Weighted chart values followed by a frame for the field of
idempotents are coordinates that are static near the vertices. -/
theorem exists_coordinates_of_frame (hh : 0 < h)
    (hdim : ∀ k, ∀ a ∈ rectangleVertexEdges k, d ≤ Module.finrank ℝ (S a (Sum.inr k)))
    {κ : ℝ × ℝ → ℝ} (hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1) {δ εΛ : ℝ}
    {Ω : Set (ℝ × ℝ)} {Λ : ℝ × ℝ → (ι ⊕ Fin 4 → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hΛ : IsRectangleFrame h (GLUA.tangentProjector c w g) (rectangleProjection 0)
      (rectangleProjection 1) (rectangleProjection 2) (rectangleProjection 3)
      (rectangleEdgeSubspace h w S 0) (rectangleEdgeSubspace h w S 1)
      (rectangleEdgeSubspace h w S 2) (rectangleEdgeSubspace h w S 3) κ R δ εΛ Ω Λ) :
    ∃ (F : (ℝ × ℝ) × X → Fin d → ℂ) (O : Set ((ℝ × ℝ) × X)),
      IsRectangleCoordinates h T g (fun k => c (Sum.inr k)) Ω κ
        (fun k p => (Λ p).comp (rectangleComponent k)) F O (R + 1) δ (min ε εΛ) := by
  have hR := H.one_le_time
  have hRh := H.height_lt_time
  set W := rectangleEdgeSubspace h w S with hW
  set Γ : Fin 4 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun k p => (Λ p).comp (rectangleComponent k) with hΓ
  let ξ : (ℝ × ℝ) × X → ι ⊕ Fin 4 → Fin d → ℂ := fun q i =>
    if q.2 ∈ (c i).source then w i q.1 • c i q.2 else 0
  let F : (ℝ × ℝ) × X → Fin d → ℂ := fun q => Λ q.1 (ξ q)
  let O : Set ((ℝ × ℝ) × X) := {q | q.1 ∈ Ω ∧ ∀ i, q.1 ∈ C i → q.2 ∈ (c i).source}
  have hO : IsOpen O := by
    have he : O = Prod.fst ⁻¹' Ω ∩ ⋂ i, ((Prod.fst : (ℝ × ℝ) × X → ℝ × ℝ) ⁻¹' (C i)ᶜ ∪
        Prod.snd ⁻¹' (c i).source) := by
      ext q; simp [O, imp_iff_not_or]
    rw [he]
    exact (hΛ.isOpen.preimage continuous_fst).inter (isOpen_iInter_of_finite fun i =>
      ((H.isClosed_support i).isOpen_compl.preimage continuous_fst).union
        ((c i).open_source.preimage continuous_snd))
  have hwsrc : ∀ {q : (ℝ × ℝ) × X}, q ∈ O → ∀ {i}, w i q.1 ≠ 0 → q.2 ∈ (c i).source :=
    fun hq i hi => hq.2 i (H.tsupport_subset i (subset_tsupport _ hi))
  -- the regions near the vertices
  have hregion : ∀ k, ∀ p ∈ rectangleEndRegion h Ω (R + 1) δ (min ε εΛ) k,
      p ∈ rectangleRegion h R ε k ∧ p ∈ Ω := by
    intro k p hp
    fin_cases k
    · have ht : p.2 < -(R + 1) := hp.2
      exact ⟨show p.2 ≤ -R by linarith, hΛ.mem_of_far p (lt_abs.2 (Or.inr (by linarith)))⟩
    · exact ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hp.2), hp.1⟩
    · exact ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hp.2), hp.1⟩
    · have ht : R + 1 < p.2 := hp.2
      exact ⟨show R ≤ p.2 by linarith, hΛ.mem_of_far p (lt_abs.2 (Or.inl (by linarith)))⟩
  have hback : ∀ p ∈ ball ((0, h) : ℝ × ℝ) (min ε εΛ),
      ‖p + (0, -h)‖ < εΛ ∧ p + (0, -h) + (0, h) = p := fun p hp => by
    refine ⟨?_, by simp [add_assoc, Prod.mk_zero_zero]⟩
    refine (lt_of_eq_of_lt ?_ (mem_ball.1 hp)).trans_le (min_le_right _ _)
    simp [dist_eq_norm, sub_eq_add_neg]
  have hξend : ∀ k, ∀ p ∈ rectangleEndRegion h Ω (R + 1) δ (min ε εΛ) k,
      ∀ z ∈ (c (Sum.inr k)).source, ξ (p, z) = rectangleComponent k (c (Sum.inr k) z) := by
    intro k p hp z hz
    funext i
    rcases eq_or_ne i (Sum.inr k) with rfl | hi
    · simp [ξ, hz, (H.region k p (hregion k p hp).1).1, rectangleComponent]
    · simp [ξ, H.weight_eq_zero (hregion k p hp).1 hi, rectangleComponent, Pi.single_eq_of_ne hi]
  have hmap : ∀ a, ∀ p ∈ rectangleOpenEdge h a, MapsTo (Λ p) (W a) (CR.realSubspace d) := by
    rintro a ⟨s, t⟩ hp
    fin_cases a <;> simp [rectangleOpenEdge] at hp
    · subst hp; exact hΛ.mapsTo_one t
    · obtain ⟨rfl, ht⟩ := hp; exact hΛ.mapsTo_lower t ht
    · obtain ⟨rfl, ht, ht'⟩ := hp; exact hΛ.mapsTo_middle t ht ht'
    · obtain ⟨rfl, ht⟩ := hp; exact hΛ.mapsTo_upper t ht
  have hinj : ∀ k, ∀ p ∈ rectangleEndRegion h Ω (R + 1) δ (min ε εΛ) k,
      Function.Injective (Γ k p) := by
    intro k p hp
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    suffices h0 : rectangleComponent (ι := ι) k u = 0 by
      simpa [rectangleComponent] using congrFun h0 (Sum.inr k)
    fin_cases k
    · exact hΛ.injective_neg p.1 hp.1 p.2 (le_of_lt (show p.2 < -(R + 1) from hp.2)) _
        (rectangleProjection_component _ u) hu
    · exact hΛ.injective_first p ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _)) _
        (rectangleProjection_component _ u) hu
    · obtain ⟨hn, he⟩ := hback p hp.2
      exact hΛ.injective_second _ hn _ (rectangleProjection_component _ u) (by rw [he]; exact hu)
    · exact hΛ.injective_pos p.1 hp.1 p.2 (le_of_lt (show R + 1 < p.2 from hp.2)) _
        (rectangleProjection_component _ u) hu
  refine ⟨F, O, ?_, ?_, hΛ.delta_pos, lt_min H.eps_pos hΛ.eps_pos,
    (min_le_left _ _).trans H.eps_le, (min_le_left _ _).trans H.eps_le_height,
    hΛ.isOpen, hΛ.subset_domain, hκ, hO, ?_, ?_, ?_, ?_, ?_, hinj, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · -- smoothness
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hfr : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ))
        𝓘(ℝ, (ι ⊕ Fin 4 → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞
        (fun q : (ℝ × ℝ) × X => Λ q.1) q :=
      (hΛ.contDiffOn.contDiffAt (hΛ.isOpen.mem_nhds hq.1)).contMDiffAt.comp q contMDiffAt_fst
    refine hfr.clm_apply (contMDiffAt_pi_space.2 fun i => ?_)
    by_cases hi : q.1 ∈ C i
    · have hsrc := hq.2 i hi
      refine (((H.contDiff_weight i).contMDiff.contMDiffAt.comp q contMDiffAt_fst).smul
        (((H.smooth_charts i).1.contMDiffAt ((c i).open_source.mem_nhds hsrc)).comp q
          contMDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [((c i).open_source.preimage continuous_snd).mem_nhds hsrc] with r hr
      simp [ξ, mem_preimage.1 hr]
    · refine (contMDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [((H.isClosed_support i).isOpen_compl.preimage continuous_fst).mem_nhds hi]
        with r hr
      simp [ξ, image_eq_zero_of_notMem_tsupport fun hm => hr (H.tsupport_subset i hm)]
  · -- along `g`
    intro p hp
    have hgO : (p, g p) ∈ O :=
      ⟨hΛ.subset_domain hp, fun i hi => H.graph_mem i p ⟨hi, hp.1⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, w k p ≠ 0 := by
      by_contra! h0
      simpa [h0] using H.sum_eq_one p hp.1
    have hev : ∀ᶠ y in 𝓝 (g p), ∀ i, w i p ≠ 0 → y ∈ (c i).source :=
      eventually_all.2 fun i => by
        by_cases hi : w i p = 0
        · exact Eventually.of_forall fun y h => absurd hi h
        · exact mem_of_superset ((c i).open_source.mem_nhds (hwsrc hgO hi)) fun y hy _ => hy
    have hderiv : ∀ v, GLUA.sliceDeriv F (p, g p) v =
        Λ p fun i => w i p • GLUA.coordDeriv (c i) (g p) v := fun v => by
      refine GLUA.coordDeriv_weighted H.smooth_charts (hwsrc hgO hk)
        (fun i hi => hwsrc hgO hi) (κ := fun _ => 0) ?_ v
      filter_upwards [hev] with y hy
      refine congrArg (Λ p) (funext fun i => ?_)
      rcases eq_or_ne (w i p) 0 with hi | hi
      · simp [ξ, hi]
      · simp [ξ, hy i hi]
    have hi : Function.Injective (GLUA.sliceDeriv F (p, g p)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hderiv] at hv
      obtain ⟨hfix, hzero⟩ := GLUA.tangentProjector_embed H.smooth_charts H.tsupport_subset
        H.graph_mem H.sum_eq_one hp.1 v
      exact hzero (hΛ.injective p hp _ hfix hv)
    exact ⟨hgO, hi, LinearMap.surjective_of_injective
      (f := (GLUA.sliceDeriv F (p, g p)).toLinearMap) hi⟩
  · -- the domain near a vertex
    intro k p hp z
    obtain ⟨hr, hpΩ⟩ := hregion k p hp
    exact ⟨fun hz => hz.2 _ (((H.region k p hr).2 _).2 rfl),
      fun hz => ⟨hpΩ, fun i hi => ((H.region k p hr).2 i).1 hi ▸ hz⟩⟩
  · intro k p hp z hz
    exact congrArg (Λ p) (hξend k p hp z hz)
  · exact fun k => (hΛ.contDiffOn.continuousOn.mono fun p hp => (hregion k p hp).2).clm_comp
      continuousOn_const
  · -- static
    intro k p hp q hq hpq
    suffices he : Λ p = Λ q from congrArg (·.comp (rectangleComponent k)) he
    fin_cases k
    · rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), show p.1 = q.1 from hpq]
      exact hΛ.static_neg _ _ _ (le_of_lt hp.2) (le_of_lt hq.2)
    · exact hΛ.static_first p q ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _))
        ((mem_ball_zero_iff.1 hq.2).trans_le (min_le_right _ _)) hpq
    · obtain ⟨hnp, hep⟩ := hback p hp.2
      obtain ⟨hnq, heq⟩ := hback q hq.2
      rw [← hep, ← heq]
      exact hΛ.static_second _ _ hnp hnq hpq
    · rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), show p.1 = q.1 from hpq]
      exact hΛ.static_pos _ _ _ (le_of_lt hp.2) (le_of_lt hq.2)
  · -- real over the edges
    intro a p hp z hz hzT
    refine hmap a p hp (mem_rectangleEdgeSubspace.2 fun i hi => ?_)
    obtain ⟨p', hp', hne⟩ := hi
    by_cases hzs : z ∈ (c i).source
    · simp only [ξ, hzs, if_true]
      exact (S a i).smul_mem _ ((H.flattened i a p' hp' hne z hzs).1 hzT)
    · simp [ξ, hzs]
  · -- exactly the real vectors
    intro k a p hp z hz
    have ha := mem_rectangleVertexEdges_of_region (show h < R + 1 by linarith) hh
      ((min_le_left _ _).trans H.eps_le) ((min_le_left _ _).trans H.eps_le_height) hp.1 hp.2
    obtain ⟨p', hp', hne⟩ := H.exists_weight_ne_zero hh ha
    rw [H.flattened _ a p' hp' hne z hz]
    exact mem_iff_of_mapsTo_real (hinj k p hp.2) (hdim k a ha)
      (fun u hu => hmap a p hp.1 (component_mem_rectangleEdgeSubspace hu)) _

end IsRectangleAtlas

/-- The sets over the closed edges contain the values of `g`. -/
theorem IsRectangleData.mem_closedEdge {h : ℝ} {T : Fin 4 → Set X} {vert : Fin 4 → X}
    {g : ℝ × ℝ → X} {e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)}
    {S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)} (H : IsRectangleData h T vert g e S) (a : Fin 4)
    {p : ℝ × ℝ} (hp : p ∈ rectangleClosedEdge h a) : g p ∈ T a := by
  have hh := H.height_pos
  have hvert : ∀ k, a ∈ rectangleVertexEdges k → vert k ∈ T a := fun k ha => by
    rw [H.chart_edge k a ha _ (H.mem_source k), H.chart_zero]
    exact (S k a).zero_mem
  by_cases h0 : p = 0
  · subst h0
    rw [H.map_zero]
    refine hvert 1 ?_
    fin_cases a <;> simp [rectangleClosedEdge, rectangleVertexEdges] at hp ⊢
    linarith
  by_cases h1 : p = (0, h)
  · subst h1
    rw [H.map_height]
    refine hvert 2 ?_
    fin_cases a <;> simp [rectangleClosedEdge, rectangleVertexEdges] at hp ⊢
    linarith
  refine H.mem_edge a p ?_
  obtain ⟨s, t⟩ := p
  fin_cases a <;> simp [rectangleClosedEdge, rectangleOpenEdge, Prod.ext_iff] at hp h0 h1 ⊢ <;>
    grind

namespace IsRectangleData

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {h : ℝ} {T : Fin 4 → Set X} {vert : Fin 4 → X}
  {g : ℝ × ℝ → X} {e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)}
include S

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fintype ι] in
/-- A copy of `ℝ^d` in a subspace at a puncture, in its component. -/
theorem exists_puncture_copy (H : IsRectangleData h T vert g e S) {k a : Fin 4}
    (ha : a ∈ rectangleVertexEdges k) (w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ) :
    ∃ j : (Fin d → ℝ) →ₗ[ℝ] (ι ⊕ Fin 4 → Fin d → ℂ), Function.Injective j ∧ ∀ x,
      j x ∈ rectangleEdgeSubspace h w
          (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a ∧
        rectangleProjection k (j x) = j x := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (H.le_finrank k a ha)
  refine ⟨(rectangleComponent k).toLinearMap ∘ₗ (S k a).subtype ∘ₗ
      Fintype.linearCombination ℝ f, fun x y hxy => ?_,
    fun x => ⟨component_mem_rectangleEdgeSubspace (Fintype.linearCombination ℝ f x).2,
      rectangleProjection_component _ _⟩⟩
  refine hf.fintypeLinearCombination_injective (Subtype.ext ?_)
  simpa [rectangleComponent] using congrFun hxy (Sum.inr k)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fintype ι] in
/-- At a puncture the vectors compatible with both edges there are zero. -/
theorem puncture_eq_zero {k a b : Fin 4} (hab : Disjoint (S k a) (S k b))
    {w : ι ⊕ Fin 4 → ℝ × ℝ → ℝ}
    (ha : ∃ p ∈ rectangleClosedEdge h a, w (Sum.inr k) p ≠ 0)
    (hb : ∃ p ∈ rectangleClosedEdge h b, w (Sum.inr k) p ≠ 0) (v : ι ⊕ Fin 4 → Fin d → ℂ)
    (hva : v ∈ rectangleEdgeSubspace h w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a)
    (hvb : v ∈ rectangleEdgeSubspace h w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) b)
    (hv : rectangleProjection k v = v) : v = 0 := by
  refine (eq_rectangleComponent hv).trans ?_
  rw [Submodule.disjoint_def.1 hab (v (Sum.inr k)) (mem_rectangleEdgeSubspace.1 hva _ ha)
    (mem_rectangleEdgeSubspace.1 hvb _ hb), _root_.map_zero]

/-- **Coordinates exist, prescribed at the upper end**: there they are `A`, which carries the two
subspaces to the real vectors, followed by the chart. -/
theorem exists_coordinates (H : IsRectangleData h T vert g e S)
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₁ : MapsTo (A 1) (S 3 0) (realVectors d)) (hA₀ : MapsTo (A 0) (S 3 3) (realVectors d)) :
    ∃ Ω κ Γ F O R δ ε, IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε ∧
      ∀ p : ℝ × ℝ, R ≤ p.2 → Γ 3 p = A p.1 := by
  have hh := H.height_pos
  obtain ⟨ι, _, c, w, C, R, ε, ha⟩ := exists_rectangleAtlas hh H.continuousOn H.map_zero
    H.map_height H.mem_edge H.tendsto_bottom H.tendsto_top H.flattened H.smooth_charts
    H.mem_source (S := S) H.chart_edge
  obtain ⟨U, κ₂, hU, hUs, hκ₂, hκe⟩ := exists_extension_cornerCoord
  set κ : ℝ × ℝ → ℝ := fun p => (κ₂ p).1
  have hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1 := fun p hp => congrArg Prod.fst (hκe hp)
  have hside : ∀ t : ℝ, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, by simpa [Prod.ext_iff] using ht⟩
  have hN := ha.contDiffOn_tangentProjector H.contMDiffOn
  set N := GLUA.tangentProjector (Sum.elim c e) w g
  have hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v := fun p hp v =>
    GLUA.tangentProjector_idem ha.smooth_charts ha.tsupport_subset ha.graph_mem ha.sum_eq_one hp v
  have hcl := fun a (p : ℝ × ℝ) (hp : p ∈ rectangleClosedEdge h a) => H.mem_closedEdge a hp
  have hwt := fun {k a : Fin 4} (hka : a ∈ rectangleVertexEdges k) =>
    ha.exists_weight_ne_zero hh hka
  obtain ⟨jy, hjy, hjyc⟩ := H.exists_puncture_copy (k := 1) (a := 2) (by decide) w
  obtain ⟨jz, hjz, hjzd⟩ := H.exists_puncture_copy (k := 2) (a := 3) (by decide) w
  -- the time of the frame leaves room above the height
  set R' := max R (h + 1)
  have hR' : R ≤ R' := le_max_left _ _
  have hend : ∀ {a}, a ∈ rectangleVertexEdges 3 → ∀ η ∈ rectangleEdgeSubspace h w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a,
        η (Sum.inr 3) ∈ S 3 a := fun hne η hη =>
    mem_rectangleEdgeSubspace.1 hη _ (hwt hne)
  obtain ⟨Λ, Ω, δ, εΛ, -, hΛ, htop⟩ := exists_rectangleFrame (κ := κ) (R := R') hh hU hUs
    hκ₂.fst (fun t ht => by rw [hκ _ (hside t ht.ne)]; exact cornerCoord_fst_lower ht)
    (fun t ht => by rw [hκ _ (hside t ht.ne')]; exact cornerCoord_fst_upper ht)
    hN hid (le_max_right _ _) ha.eps_pos (ha.eps_le.trans (by norm_num)) ha.eps_le_height
    (fun p hp hR => ha.tangentProjector_eq (k := 3) hp (show R ≤ p.2 by linarith))
    (fun p hp hR => ha.tangentProjector_eq (k := 0) hp (show p.2 ≤ -R by linarith))
    (fun p hp hn => ha.tangentProjector_eq (k := 1) hp (mem_closedBall_zero_iff.2 hn.le))
    (fun p hp hn => ha.tangentProjector_eq (k := 2) ⟨by simpa using hp.1, mem_univ _⟩
      (show dist (p + (0, h)) (0, h) ≤ ε by simpa [dist_eq_norm] using hn.le))
    (fun t => ha.mapsTo_edgeSubspace hcl 0 (by simp [rectangleClosedEdge]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 1 (by simp [rectangleClosedEdge, ht]))
    (fun t ht ht' => ha.mapsTo_edgeSubspace hcl 2 (by simp [rectangleClosedEdge, ht, ht']))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 3 (by simp [rectangleClosedEdge, ht]))
    (L := fun s => (A s).comp (ContinuousLinearMap.proj (Sum.inr 3)))
    (hA.clm_comp contDiff_const)
    (fun s hs v hv h0 => (eq_rectangleComponent hv).trans (by
      rw [show v (Sum.inr 3) = 0 from (map_eq_zero_iff _ (hAinj s hs)).1 h0, _root_.map_zero]))
    (fun η hη => hA₁ (hend (by decide) η hη))
    (fun η hη => hA₀ (hend (by decide) η hη)) hjy hjyc
    (fun v hb hc hv => puncture_eq_zero H.disjoint_first (hwt (by decide)) (hwt (by decide))
      v hb hc hv) hjz hjzd
    (fun v hc hd hv => puncture_eq_zero H.disjoint_second (hwt (by decide)) (hwt (by decide))
      v hc hd hv)
  have ha' : IsRectangleAtlas h T g (Sum.elim c e) w C
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) R' ε :=
    { ha with
      one_le_time := ha.one_le_time.trans hR'
      height_lt_time := ha.height_lt_time.trans_le hR'
      region := fun k p hp => ha.region k p (by
        fin_cases k
        exacts [show p.2 ≤ -R from le_trans (show p.2 ≤ -R' from hp) (by linarith),
          show p ∈ closedBall 0 ε from hp, show p ∈ closedBall (0, h) ε from hp,
          show R ≤ p.2 from hR'.trans (show R' ≤ p.2 from hp)]) }
  obtain ⟨F, O, hF⟩ := ha'.exists_coordinates_of_frame hh
    (fun k a hne => H.le_finrank k a hne) hκ hΛ
  refine ⟨Ω, κ, _, F, O, _, δ, _, hF, fun p hp => ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  show Λ (p.1, p.2) (rectangleComponent 3 u) = _
  rw [htop p.1 p.2 hp]
  simp [rectangleProjection, rectangleComponent]

end IsRectangleData

end FloerAnalysis
