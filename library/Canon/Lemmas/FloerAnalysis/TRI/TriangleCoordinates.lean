/-
Coordinates along a triangle that are static at the three vertices.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.FibreInverse
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameExists

/-!
# Static coordinates along a triangle

A map of the strip that is smooth off the origin, converges at the three vertices and has its
edges in three sets that charts flatten has coordinates `z ↦ F (p, z)` near its values: the chart
values with weights, followed by a frame.  Near a vertex they are a linear image of the chart
there that depends on one variable only, they are real on the three sets over the edges, and at
one of the two ends of the strip the linear image is prescribed.

## Main definitions

* `FloerAnalysis.triangleEnd`, `FloerAnalysis.endAbscissa`: the regions near the vertices and the
  variables there.
* `FloerAnalysis.IsTriangleData`: the map, the charts at the vertices and the three sets.
* `FloerAnalysis.IsTriangleCoordinates`: the properties of the coordinates.
* `FloerAnalysis.vertexComponent`, `FloerAnalysis.endProjection`, `FloerAnalysis.edgeSubspace`:
  one component, the projection to it and the vectors compatible with an edge.

## Main results

* `FloerAnalysis.IsTriangleData.exists_coordinates_top`: prescribed at the upper end.
* `FloerAnalysis.IsTriangleData.exists_coordinates_bottom`: prescribed at the lower end.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- The regions near the vertices: the low band, the part of `Ω` within `ε` of the origin, the
high band. -/
def triangleEnd (Ω : Set (ℝ × ℝ)) (R δ ε : ℝ) : Fin 3 → Set (ℝ × ℝ) :=
  ![Ioo (-δ) (1 + δ) ×ˢ Iio (-R), Ω ∩ ball 0 ε, Ioo (-δ) (1 + δ) ×ˢ Ioi R]

/-- The variable of static coordinates near a vertex: `κ` at the origin, else the abscissa. -/
def endAbscissa (κ : ℝ × ℝ → ℝ) : Fin 3 → ℝ × ℝ → ℝ :=
  ![Prod.fst, κ, Prod.fst]

/-- The regions near the vertices are open. -/
theorem isOpen_triangleEnd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (R δ ε : ℝ) (k : Fin 3) :
    IsOpen (triangleEnd Ω R δ ε k) := by
  fin_cases k
  exacts [isOpen_Ioo.prod isOpen_Iio, hΩ.inter isOpen_ball, isOpen_Ioo.prod isOpen_Ioi]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map `g` of the strip, with charts `e` at its three vertices `vert` that flatten the three
sets `T` there to the subspaces `S`, of dimension at least `d`. -/
structure IsTriangleData (T : Fin 3 → Set X) (vert : Fin 3 → X) (g : ℝ × ℝ → X)
    (e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ))
    (S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)) : Prop where
  continuousOn : ContinuousOn g strip
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g triangleStrip
  map_zero : g 0 = vert 1
  mem_edge : ∀ a, ∀ p ∈ openEdge a, g p ∈ T a
  tendsto_bottom : ∀ U ∈ 𝓝 (vert 0), ∃ M, ∀ p ∈ strip, p.2 ≤ -M → g p ∈ U
  tendsto_top : ∀ U ∈ 𝓝 (vert 2), ∃ M, ∀ p ∈ strip, M ≤ p.2 → g p ∈ U
  smooth_charts : GLUA.AreSmoothCharts e
  mem_source : ∀ k, vert k ∈ (e k).source
  chart_zero : ∀ k, e k (vert k) = 0
  flattened : ∀ a, GLUB.IsFlattened (d := d) (T a)
  chart_edge : ∀ k a, a ≠ oppositeEdge k → ∀ z ∈ (e k).source, z ∈ T a ↔ e k z ∈ S k a
  le_finrank : ∀ k a, a ≠ oppositeEdge k → d ≤ Module.finrank ℝ (S k a)
  disjoint_corner : Disjoint (S 1 1) (S 1 2)

/-- Coordinates `F` on the open set `O` along `g`: near the vertex `k` the linear image `Γ k` of
the chart `e k`, depending on one variable only, and real on the sets `T` over the edges. -/
structure IsTriangleCoordinates (T : Fin 3 → Set X) (g : ℝ × ℝ → X)
    (e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (κ : ℝ × ℝ → ℝ)
    (Γ : Fin 3 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (F : (ℝ × ℝ) × X → Fin d → ℂ)
    (O : Set ((ℝ × ℝ) × X)) (R δ ε : ℝ) : Prop where
  one_le_time : 1 ≤ R
  delta_pos : 0 < δ
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  isOpen_domain : IsOpen Ω
  subset_domain : triangleStrip ⊆ Ω
  abscissa : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O
  graph : ∀ p ∈ triangleStrip, (p, g p) ∈ O ∧ Function.Bijective (GLUA.sliceDeriv F (p, g p))
  mem_end : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ z : X, (p, z) ∈ O ↔ z ∈ (e k).source
  value_end : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ z ∈ (e k).source, F (p, z) = Γ k p (e k z)
  continuousOn_end : ∀ k, ContinuousOn (Γ k) (triangleEnd Ω R δ ε k)
  injective_end : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, Function.Injective (Γ k p)
  static_end : ∀ k, ∀ p ∈ triangleEnd Ω R δ ε k, ∀ q ∈ triangleEnd Ω R δ ε k,
    endAbscissa κ k p = endAbscissa κ k q → Γ k p = Γ k q
  edge_mem : ∀ a, ∀ p ∈ openEdge a, ∀ z : X, (p, z) ∈ O → z ∈ T a → F (p, z) ∈ realVectors d
  edge_end : ∀ k a, ∀ p ∈ openEdge a ∩ triangleEnd Ω R δ ε k, ∀ z ∈ (e k).source,
    z ∈ T a ↔ Γ k p (e k z) ∈ realVectors d

/-- The real vectors have dimension `d`. -/
theorem finrank_realSubspace : Module.finrank ℝ (CR.realSubspace d) = d := by
  let f : CR.realSubspace d →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearMap.pi fun k => Complex.reLm.comp (LinearMap.proj k)).comp (CR.realSubspace d).subtype
  have hf : Function.Bijective f :=
    ⟨fun v w h => Subtype.ext (funext fun k => Complex.ext (by simpa [f] using congrFun h k)
      ((v.2 k).trans (w.2 k).symm)),
      fun a => ⟨⟨fun k => (a k : ℂ), fun k => Complex.ofReal_im _⟩, funext fun k => by simp [f]⟩⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fin_fun]

/-- An injective map of a subspace of dimension at least `d` into the real vectors has exactly
that subspace as the preimage of the real vectors. -/
theorem mem_iff_of_mapsTo_real {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : Function.Injective L)
    {S : Submodule ℝ (Fin d → ℂ)} (hS : d ≤ Module.finrank ℝ S)
    (hmap : ∀ u ∈ S, L u ∈ CR.realSubspace d) (u : Fin d → ℂ) :
    u ∈ S ↔ L u ∈ CR.realSubspace d := by
  refine ⟨hmap u, fun hu => ?_⟩
  have he : S.map (L : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) = CR.realSubspace d := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, hv, rfl⟩; exact hmap v hv) ?_
    rw [finrank_realSubspace, (Submodule.equivMapOfInjective _ hL S).finrank_eq.symm]
    exact hS
  obtain ⟨v, hv, hvu⟩ := he ▸ hu
  exact hL hvu ▸ hv

variable {ι : Type} [Fintype ι]

open Classical in
/-- The inclusion of the component of the chart at the vertex `k`. -/
def vertexComponent (k : Fin 3) :
    (Fin d → ℂ) →L[ℝ] (ι ⊕ Fin 3 → Fin d → ℂ) :=
  ContinuousLinearMap.single ℝ (fun _ : ι ⊕ Fin 3 => Fin d → ℂ) (Sum.inr k)

/-- The projection to the component of the chart at the vertex `k`. -/
def endProjection (k : Fin 3) :
    (ι ⊕ Fin 3 → Fin d → ℂ) →L[ℝ] (ι ⊕ Fin 3 → Fin d → ℂ) :=
  (vertexComponent k).comp (ContinuousLinearMap.proj (Sum.inr k))

/-- The vectors whose components lie in `S a`, for the charts that count on the edge `a`. -/
def edgeSubspace (w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ)
    (S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ)) (a : Fin 3) :
    Submodule ℝ (ι ⊕ Fin 3 → Fin d → ℂ) :=
  ⨅ i, ⨅ (_ : ∃ p ∈ closedEdge a, w i p ≠ 0), (S a i).comap (LinearMap.proj i)

omit [Fintype ι] in
/-- Membership in the vectors compatible with an edge. -/
theorem mem_edgeSubspace {w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ}
    {S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ)} {a : Fin 3}
    {η : ι ⊕ Fin 3 → Fin d → ℂ} :
    η ∈ edgeSubspace w S a ↔ ∀ i, (∃ p ∈ closedEdge a, w i p ≠ 0) → η i ∈ S a i := by
  simp [edgeSubspace, Submodule.mem_iInf]

omit [Fintype ι] in
/-- A component is fixed by its projection. -/
theorem endProjection_component (k : Fin 3) (u : Fin d → ℂ) :
    endProjection (ι := ι) k (vertexComponent k u) = vertexComponent k u := by
  classical
  simp [endProjection, vertexComponent]

omit [Fintype ι] in
/-- A fixed vector of a projection is its component. -/
theorem eq_component {k : Fin 3} {η : ι ⊕ Fin 3 → Fin d → ℂ} (h : endProjection k η = η) :
    η = vertexComponent k (η (Sum.inr k)) := by
  simpa [endProjection] using h.symm

omit [Fintype ι] in
/-- A component vector lies in the subspace of an edge when its value lies in that of its chart. -/
theorem component_mem_edgeSubspace {w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ}
    {S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ)} {a k : Fin 3} {u : Fin d → ℂ}
    (hu : u ∈ S a (Sum.inr k)) : vertexComponent k u ∈ edgeSubspace w S a := by
  classical
  refine mem_edgeSubspace.2 fun i _ => ?_
  rcases eq_or_ne i (Sum.inr k) with rfl | hi
  · simpa [vertexComponent] using hu
  · simp [vertexComponent, Pi.single_eq_of_ne hi]

namespace IsTriangleAtlas

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 3 → Set X} {g : ℝ × ℝ → X}
  {c : ι ⊕ Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)} {w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ}
  {C : ι ⊕ Fin 3 → Set (ℝ × ℝ)} {S : Fin 3 → ι ⊕ Fin 3 → Submodule ℝ (Fin d → ℂ)}
  {R ε : ℝ} (h : IsTriangleAtlas T g c w C S R ε)
include h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a vertex the field of idempotents is the projection to the component there. -/
theorem tangentProjector_eq {k : Fin 3} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hk : p ∈ vertexRegion R ε k) : GLUA.tangentProjector c w g p = endProjection k := by
  classical
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [GLUA.tangentProjector_single (h.region k p hk).1 (fun i hi => h.weight_eq_zero hk hi)
    (h.graph_mem _ p ⟨((h.region k p hk).2 _).2 rfl, hp⟩)]
  simp [endProjection, vertexComponent]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field of idempotents is smooth on the whole strip. -/
theorem contDiffOn_tangentProjector (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g
    triangleStrip) : ContDiffOn ℝ ∞ (GLUA.tangentProjector c w g) strip := by
  have hoff := GLUA.contDiffOn_tangentProjector_of_subset h.smooth_charts h.tsupport_subset
    h.graph_mem h.sum_eq_one h.isClosed_support h.contDiff_weight (sdiff_subset) hg
  intro p hp
  by_cases hball : p ∈ ball (0 : ℝ × ℝ) ε
  · refine (contDiffWithinAt_const (c := endProjection (d := d) (ι := ι) 1)).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hball),
      self_mem_nhdsWithin] with q hq hqs
    exact h.tangentProjector_eq hqs (k := 1) (ball_subset_closedBall hq)
  · have hne : p ≠ 0 := fun h0 => hball (h0 ▸ mem_ball_self h.eps_pos)
    exact (hoff p ⟨hp, hne⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field of idempotents preserves the vectors compatible with an edge. -/
theorem mapsTo_edgeSubspace (hgT : ∀ a, ∀ p ∈ closedEdge a, g p ∈ T a) (a : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ closedEdge a) :
    MapsTo (GLUA.tangentProjector c w g p) (edgeSubspace w S a) (edgeSubspace w S a) := by
  intro η hη
  refine mem_edgeSubspace.2 fun i _ => ?_
  rcases eq_or_ne (w i p) 0 with h0 | h0
  · simp [GLUA.tangentProjector_apply, h0]
  · exact GLUA.mapsTo_tangentProjector h.smooth_charts h.tsupport_subset h.graph_mem
      (closedEdge_subset a hp) (hgT a p hp) (fun j hj => h.flattened j a p hp hj)
      (fun j hj => mem_edgeSubspace.1 hη j ⟨p, hp, hj⟩) i h0

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The chart of a vertex counts on the two edges there. -/
theorem exists_weight_ne_zero {k a : Fin 3} (ha : a ≠ oppositeEdge k) :
    ∃ p ∈ closedEdge a, w (Sum.inr k) p ≠ 0 := by
  have hpt : ∀ p ∈ closedEdge a, p ∈ vertexRegion R ε k → ∃ p ∈ closedEdge a,
      w (Sum.inr k) p ≠ 0 := fun p hp hk => ⟨p, hp, by rw [(h.region k p hk).1]; exact one_ne_zero⟩
  have hR := h.one_le_time
  have hε := h.eps_pos
  fin_cases k <;> fin_cases a <;> simp [oppositeEdge] at ha
  · exact hpt (1, -R) (by simp [closedEdge]) (by simp [vertexRegion])
  · exact hpt (0, -R) (by simp [closedEdge]; linarith) (by simp [vertexRegion])
  · exact hpt 0 (by simp [closedEdge]) (by simp [vertexRegion]; linarith)
  · exact hpt 0 (by simp [closedEdge]) (by simp [vertexRegion]; linarith)
  · exact hpt (1, R) (by simp [closedEdge]) (by simp [vertexRegion])
  · exact hpt (0, R) (by simp [closedEdge]; linarith) (by simp [vertexRegion])

open Classical in
/-- **Coordinates from a frame.**  Weighted chart values followed by a frame for the field of
idempotents are coordinates that are static near the vertices. -/
theorem exists_coordinates_of_frame
    (hdim : ∀ k a, a ≠ oppositeEdge k → d ≤ Module.finrank ℝ (S a (Sum.inr k)))
    {κ : ℝ × ℝ → ℝ} (hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1) {δ εΛ : ℝ}
    {Ω : Set (ℝ × ℝ)} {Λ : ℝ × ℝ → (ι ⊕ Fin 3 → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hΛ : IsTriangleFrame (GLUA.tangentProjector c w g) (endProjection 0) (endProjection 1)
      (endProjection 2) (edgeSubspace w S 0) (edgeSubspace w S 1) (edgeSubspace w S 2) κ R δ εΛ
      Ω Λ) :
    ∃ (F : (ℝ × ℝ) × X → Fin d → ℂ) (O : Set ((ℝ × ℝ) × X)),
      IsTriangleCoordinates T g (fun k => c (Sum.inr k)) Ω κ
        (fun k p => (Λ p).comp (vertexComponent k)) F O (R + 1) δ (min ε εΛ) := by
  have hR := h.one_le_time
  set W := edgeSubspace w S with hW
  set Γ : Fin 3 → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun k p => (Λ p).comp (vertexComponent k) with hΓ
  let ξ : (ℝ × ℝ) × X → ι ⊕ Fin 3 → Fin d → ℂ := fun q i =>
    if q.2 ∈ (c i).source then w i q.1 • c i q.2 else 0
  let F : (ℝ × ℝ) × X → Fin d → ℂ := fun q => Λ q.1 (ξ q)
  let O : Set ((ℝ × ℝ) × X) := {q | q.1 ∈ Ω ∧ ∀ i, q.1 ∈ C i → q.2 ∈ (c i).source}
  have hO : IsOpen O := by
    have he : O = Prod.fst ⁻¹' Ω ∩ ⋂ i, ((Prod.fst : (ℝ × ℝ) × X → ℝ × ℝ) ⁻¹' (C i)ᶜ ∪
        Prod.snd ⁻¹' (c i).source) := by
      ext q; simp [O, imp_iff_not_or]
    rw [he]
    exact (hΛ.isOpen.preimage continuous_fst).inter (isOpen_iInter_of_finite fun i =>
      ((h.isClosed_support i).isOpen_compl.preimage continuous_fst).union
        ((c i).open_source.preimage continuous_snd))
  have hwsrc : ∀ {q : (ℝ × ℝ) × X}, q ∈ O → ∀ {i}, w i q.1 ≠ 0 → q.2 ∈ (c i).source :=
    fun hq i hi => hq.2 i (h.tsupport_subset i (subset_tsupport _ hi))
  -- the regions near the vertices
  have hregion : ∀ k, ∀ p ∈ triangleEnd Ω (R + 1) δ (min ε εΛ) k,
      p ∈ vertexRegion R ε k ∧ p ∈ Ω := by
    intro k p hp
    fin_cases k
    · have ht : p.2 < -(R + 1) := hp.2
      exact ⟨show p.2 ≤ -R by linarith, hΛ.mem_of_far p (lt_abs.2 (Or.inr (by linarith)))⟩
    · exact ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hp.2), hp.1⟩
    · have ht : R + 1 < p.2 := hp.2
      exact ⟨show R ≤ p.2 by linarith, hΛ.mem_of_far p (lt_abs.2 (Or.inl (by linarith)))⟩
  have hξend : ∀ k, ∀ p ∈ triangleEnd Ω (R + 1) δ (min ε εΛ) k, ∀ z ∈ (c (Sum.inr k)).source,
      ξ (p, z) = vertexComponent k (c (Sum.inr k) z) := by
    intro k p hp z hz
    funext i
    rcases eq_or_ne i (Sum.inr k) with rfl | hi
    · simp [ξ, hz, (h.region k p (hregion k p hp).1).1, vertexComponent]
    · simp [ξ, h.weight_eq_zero (hregion k p hp).1 hi, vertexComponent, Pi.single_eq_of_ne hi]
  have hmap : ∀ a, ∀ p ∈ openEdge a, MapsTo (Λ p) (W a) (CR.realSubspace d) := by
    rintro a ⟨s, t⟩ hp
    fin_cases a <;> simp [openEdge] at hp
    · subst hp; exact hΛ.mapsTo_one t
    · obtain ⟨rfl, ht⟩ := hp; exact hΛ.mapsTo_lower t ht
    · obtain ⟨rfl, ht⟩ := hp; exact hΛ.mapsTo_upper t ht
  have hinj : ∀ k, ∀ p ∈ triangleEnd Ω (R + 1) δ (min ε εΛ) k, Function.Injective (Γ k p) := by
    intro k p hp
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    suffices h0 : vertexComponent (ι := ι) k u = 0 by
      simpa [vertexComponent] using congrFun h0 (Sum.inr k)
    fin_cases k
    · exact hΛ.injective_neg p.1 hp.1 p.2 (le_of_lt (show p.2 < -(R + 1) from hp.2)) _
        (endProjection_component _ u) hu
    · exact hΛ.injective_zero p ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _)) _
        (endProjection_component _ u) hu
    · exact hΛ.injective_pos p.1 hp.1 p.2 (le_of_lt (show R + 1 < p.2 from hp.2)) _
        (endProjection_component _ u) hu
  have hedge : ∀ k a, ∀ p ∈ openEdge a ∩ triangleEnd Ω (R + 1) δ (min ε εΛ) k,
      a ≠ oppositeEdge k := by
    rintro k a ⟨s, t⟩ ⟨hp, hpk⟩ rfl
    fin_cases k
    · simp [openEdge, oppositeEdge, triangleEnd] at hp hpk
      linarith [hpk.2, hp.2]
    · simp [openEdge, oppositeEdge, triangleEnd, Prod.norm_def] at hp hpk
      subst hp
      simp only [abs_one] at hpk
      linarith [hpk.2.1.1, h.eps_le]
    · simp [openEdge, oppositeEdge, triangleEnd] at hp hpk
      linarith [hpk.2, hp.2]
  refine ⟨F, O, ?_, hΛ.delta_pos, lt_min h.eps_pos hΛ.eps_pos, (min_le_left _ _).trans h.eps_le,
    hΛ.isOpen, hΛ.subset_domain, hκ, hO, ?_, ?_, ?_, ?_, ?_, hinj, ?_, ?_, ?_⟩
  · linarith
  · -- smoothness
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hfr : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ))
        𝓘(ℝ, (ι ⊕ Fin 3 → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞
        (fun q : (ℝ × ℝ) × X => Λ q.1) q :=
      (hΛ.contDiffOn.contDiffAt (hΛ.isOpen.mem_nhds hq.1)).contMDiffAt.comp q contMDiffAt_fst
    refine hfr.clm_apply (contMDiffAt_pi_space.2 fun i => ?_)
    by_cases hi : q.1 ∈ C i
    · have hsrc := hq.2 i hi
      refine (((h.contDiff_weight i).contMDiff.contMDiffAt.comp q contMDiffAt_fst).smul
        (((h.smooth_charts i).1.contMDiffAt ((c i).open_source.mem_nhds hsrc)).comp q
          contMDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [((c i).open_source.preimage continuous_snd).mem_nhds hsrc] with r hr
      simp [ξ, mem_preimage.1 hr]
    · refine (contMDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [((h.isClosed_support i).isOpen_compl.preimage continuous_fst).mem_nhds hi]
        with r hr
      simp [ξ, image_eq_zero_of_notMem_tsupport fun hm => hr (h.tsupport_subset i hm)]
  · -- along `g`
    intro p hp
    have hgO : (p, g p) ∈ O :=
      ⟨hΛ.subset_domain hp, fun i hi => h.graph_mem i p ⟨hi, hp.1⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, w k p ≠ 0 := by
      by_contra! h0
      simpa [h0] using h.sum_eq_one p hp.1
    have hev : ∀ᶠ y in 𝓝 (g p), ∀ i, w i p ≠ 0 → y ∈ (c i).source :=
      eventually_all.2 fun i => by
        by_cases hi : w i p = 0
        · exact Eventually.of_forall fun y h => absurd hi h
        · exact mem_of_superset ((c i).open_source.mem_nhds (hwsrc hgO hi)) fun y hy _ => hy
    have hderiv : ∀ v, GLUA.sliceDeriv F (p, g p) v =
        Λ p fun i => w i p • GLUA.coordDeriv (c i) (g p) v := fun v => by
      refine GLUA.coordDeriv_weighted h.smooth_charts (hwsrc hgO hk)
        (fun i hi => hwsrc hgO hi) (κ := fun _ => 0) ?_ v
      filter_upwards [hev] with y hy
      refine congrArg (Λ p) (funext fun i => ?_)
      rcases eq_or_ne (w i p) 0 with hi | hi
      · simp [ξ, hi]
      · simp [ξ, hy i hi]
    have hi : Function.Injective (GLUA.sliceDeriv F (p, g p)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hderiv] at hv
      obtain ⟨hfix, hzero⟩ := GLUA.tangentProjector_embed h.smooth_charts h.tsupport_subset
        h.graph_mem h.sum_eq_one hp.1 v
      exact hzero (hΛ.injective p hp _ hfix hv)
    exact ⟨hgO, hi, LinearMap.surjective_of_injective
      (f := (GLUA.sliceDeriv F (p, g p)).toLinearMap) hi⟩
  · -- the domain near a vertex
    intro k p hp z
    obtain ⟨hr, hpΩ⟩ := hregion k p hp
    exact ⟨fun hz => hz.2 _ (((h.region k p hr).2 _).2 rfl),
      fun hz => ⟨hpΩ, fun i hi => ((h.region k p hr).2 i).1 hi ▸ hz⟩⟩
  · intro k p hp z hz
    exact congrArg (Λ p) (hξend k p hp z hz)
  · exact fun k => (hΛ.contDiffOn.continuousOn.mono fun p hp => (hregion k p hp).2).clm_comp
      continuousOn_const
  · -- static
    intro k p hp q hq hpq
    suffices he : Λ p = Λ q from congrArg (·.comp (vertexComponent k)) he
    fin_cases k
    · rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), show p.1 = q.1 from hpq]
      exact hΛ.static_neg _ _ _ (le_of_lt hp.2) (le_of_lt hq.2)
    · exact hΛ.static_zero p q ((mem_ball_zero_iff.1 hp.2).trans_le (min_le_right _ _))
        ((mem_ball_zero_iff.1 hq.2).trans_le (min_le_right _ _)) hpq
    · rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), show p.1 = q.1 from hpq]
      exact hΛ.static_pos _ _ _ (le_of_lt hp.2) (le_of_lt hq.2)
  · -- real over the edges
    intro a p hp z hz hzT
    refine hmap a p hp (mem_edgeSubspace.2 fun i hi => ?_)
    obtain ⟨p', hp', hne⟩ := hi
    by_cases hzs : z ∈ (c i).source
    · simp only [ξ, hzs, if_true]
      exact (S a i).smul_mem _ ((h.flattened i a p' hp' hne z hzs).1 hzT)
    · simp [ξ, hzs]
  · -- exactly the real vectors
    intro k a p hp z hz
    have ha := hedge k a p hp
    obtain ⟨p', hp', hne⟩ := h.exists_weight_ne_zero ha
    rw [h.flattened _ a p' hp' hne z hz]
    exact mem_iff_of_mapsTo_real (hinj k p hp.2) (hdim k a ha)
      (fun u hu => hmap a p hp.1 (component_mem_edgeSubspace hu)) _

end IsTriangleAtlas

/-- The sets over the closed edges contain the values of `g`. -/
theorem IsTriangleData.mem_closedEdge {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
    {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
    {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)} (h : IsTriangleData T vert g e S) (a : Fin 3)
    {p : ℝ × ℝ} (hp : p ∈ closedEdge a) : g p ∈ T a := by
  by_cases h0 : p = 0
  · subst h0
    have ha : a ≠ oppositeEdge 1 := by
      rintro rfl
      exact zero_ne_one (show (0 : ℝ × ℝ).1 = 1 from hp.1)
    rw [h.map_zero, h.chart_edge 1 a ha _ (h.mem_source 1), h.chart_zero]
    exact (S 1 a).zero_mem
  · refine h.mem_edge a p ?_
    obtain ⟨s, t⟩ := p
    fin_cases a <;> simp [closedEdge, openEdge] at hp h0 ⊢ <;> grind

namespace IsTriangleData

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
  {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)}
include S

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fintype ι] in
/-- A copy of `ℝ^d` in a subspace at the vertex at the origin, in its component. -/
theorem exists_corner_copy (h : IsTriangleData T vert g e S)
    {a : Fin 3} (ha : a ≠ oppositeEdge 1) (w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ) :
    ∃ j : (Fin d → ℝ) →ₗ[ℝ] (ι ⊕ Fin 3 → Fin d → ℂ), Function.Injective j ∧ ∀ x,
      j x ∈ edgeSubspace w (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a ∧
        endProjection 1 (j x) = j x := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (h.le_finrank 1 a ha)
  refine ⟨(vertexComponent 1).toLinearMap ∘ₗ (S 1 a).subtype ∘ₗ Fintype.linearCombination ℝ f,
    fun x y hxy => ?_,
    fun x => ⟨component_mem_edgeSubspace (Fintype.linearCombination ℝ f x).2,
      endProjection_component _ _⟩⟩
  refine hf.fintypeLinearCombination_injective (Subtype.ext ?_)
  simpa [vertexComponent] using congrFun hxy (Sum.inr 1)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Fintype ι] in
/-- At the origin the vectors compatible with both left edges are zero. -/
theorem corner_eq_zero (h : IsTriangleData T vert g e S)
    {w : ι ⊕ Fin 3 → ℝ × ℝ → ℝ} (hw : w (Sum.inr 1) 0 ≠ 0) (v : ι ⊕ Fin 3 → Fin d → ℂ)
    (hβ : v ∈ edgeSubspace w (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) 1)
    (hγ : v ∈ edgeSubspace w (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) 2)
    (hv : endProjection 1 v = v) : v = 0 := by
  refine (eq_component hv).trans ?_
  rw [Submodule.disjoint_def.1 h.disjoint_corner (v (Sum.inr 1))
    (mem_edgeSubspace.1 hβ _ ⟨0, by simp [closedEdge], hw⟩)
    (mem_edgeSubspace.1 hγ _ ⟨0, by simp [closedEdge], hw⟩), _root_.map_zero]

/-- **Coordinates prescribed at the upper end**: there they are `A`, which carries the two
subspaces to the real vectors, followed by the chart. -/
theorem exists_coordinates_top (h : IsTriangleData T vert g e S)
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₁ : MapsTo (A 1) (S 2 0) (realVectors d)) (hA₀ : MapsTo (A 0) (S 2 2) (realVectors d)) :
    ∃ Ω κ Γ F O R δ ε, IsTriangleCoordinates T g e Ω κ Γ F O R δ ε ∧
      ∀ p : ℝ × ℝ, R ≤ p.2 → Γ 2 p = A p.1 := by
  obtain ⟨ι, _, c, w, C, R, ε, ha⟩ := exists_triangleAtlas h.continuousOn h.map_zero h.mem_edge
    h.tendsto_bottom h.tendsto_top h.flattened h.smooth_charts h.mem_source (S := S) h.chart_edge
  obtain ⟨U, κ₂, hU, hUs, hκ₂, hκe⟩ := exists_extension_cornerCoord
  set κ : ℝ × ℝ → ℝ := fun p => (κ₂ p).1
  have hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1 := fun p hp => congrArg Prod.fst (hκe hp)
  have hside : ∀ t : ℝ, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, by simpa [Prod.ext_iff] using ht⟩
  obtain ⟨j, hj, hjγ⟩ := h.exists_corner_copy (a := 2) (by simp [oppositeEdge]) w
  have hcl := fun a (p : ℝ × ℝ) (hp : p ∈ closedEdge a) => h.mem_closedEdge a hp
  have hw1 : w (Sum.inr 1) 0 ≠ 0 := by
    rw [(ha.region 1 0 (mem_closedBall_self ha.eps_pos.le)).1]; exact one_ne_zero
  have hend : ∀ {a}, a ≠ oppositeEdge 2 → ∀ η ∈ edgeSubspace w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a,
        η (Sum.inr 2) ∈ S 2 a := fun hne η hη =>
    mem_edgeSubspace.1 hη _ (ha.exists_weight_ne_zero hne)
  obtain ⟨Λ, Ω, δ, εΛ, -, hΛ, htop⟩ := exists_triangleFrame (κ := κ) hU hUs hκ₂.fst
    (fun t ht => by rw [hκ _ (hside t ht.ne)]; exact cornerCoord_fst_lower ht)
    (fun t ht => by rw [hκ _ (hside t ht.ne')]; exact cornerCoord_fst_upper ht)
    (N := GLUA.tangentProjector (Sum.elim c e) w g) (ha.contDiffOn_tangentProjector h.contMDiffOn)
    (fun p hp v => GLUA.tangentProjector_idem ha.smooth_charts ha.tsupport_subset ha.graph_mem
      ha.sum_eq_one hp v) ha.one_le_time ha.eps_pos
    (fun p hp hR => ha.tangentProjector_eq (k := 2) hp hR)
    (fun p hp hR => ha.tangentProjector_eq (k := 0) hp hR)
    (fun p hp hn => ha.tangentProjector_eq (k := 1) hp
      (mem_closedBall_zero_iff.2 hn.le))
    (fun t => ha.mapsTo_edgeSubspace hcl 0 (by simp [closedEdge]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 1 (by simp [closedEdge, ht]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 2 (by simp [closedEdge, ht]))
    (L := fun s => (A s).comp (ContinuousLinearMap.proj (Sum.inr 2)))
    (hA.clm_comp contDiff_const)
    (fun s hs v hv h0 => (eq_component hv).trans (by
      rw [show v (Sum.inr 2) = 0 from (map_eq_zero_iff _ (hAinj s hs)).1 h0, _root_.map_zero]))
    (fun η hη => hA₁ (hend (by simp [oppositeEdge]) η hη))
    (fun η hη => hA₀ (hend (by simp [oppositeEdge]) η hη)) hj hjγ
    (fun v hβ hγ hv => h.corner_eq_zero hw1 v hβ hγ hv)
  obtain ⟨F, O, hF⟩ := ha.exists_coordinates_of_frame
    (fun k a hne => h.le_finrank k a hne) hκ hΛ
  refine ⟨Ω, κ, _, F, O, _, δ, _, hF, fun p hp => ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  show Λ (p.1, p.2) (vertexComponent 2 u) = _
  rw [htop p.1 p.2 hp]
  simp [endProjection, vertexComponent]

/-- **Coordinates prescribed at the lower end.** -/
theorem exists_coordinates_bottom (h : IsTriangleData T vert g e S)
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₁ : MapsTo (A 1) (S 0 0) (realVectors d)) (hA₀ : MapsTo (A 0) (S 0 1) (realVectors d)) :
    ∃ Ω κ Γ F O R δ ε, IsTriangleCoordinates T g e Ω κ Γ F O R δ ε ∧
      ∀ p : ℝ × ℝ, p.2 ≤ -R → Γ 0 p = A p.1 := by
  obtain ⟨ι, _, c, w, C, R, ε, ha⟩ := exists_triangleAtlas h.continuousOn h.map_zero h.mem_edge
    h.tendsto_bottom h.tendsto_top h.flattened h.smooth_charts h.mem_source (S := S) h.chart_edge
  obtain ⟨U, κ₂, hU, hUs, hκ₂, hκe⟩ := exists_extension_cornerCoord
  set κ : ℝ × ℝ → ℝ := fun p => (κ₂ p).1
  have hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1 := fun p hp => congrArg Prod.fst (hκe hp)
  have hside : ∀ t : ℝ, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, by simpa [Prod.ext_iff] using ht⟩
  obtain ⟨j, hj, hjβ⟩ := h.exists_corner_copy (a := 1) (by simp [oppositeEdge]) w
  have hcl := fun a (p : ℝ × ℝ) (hp : p ∈ closedEdge a) => h.mem_closedEdge a hp
  have hw1 : w (Sum.inr 1) 0 ≠ 0 := by
    rw [(ha.region 1 0 (mem_closedBall_self ha.eps_pos.le)).1]; exact one_ne_zero
  have hend : ∀ {a}, a ≠ oppositeEdge 0 → ∀ η ∈ edgeSubspace w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a,
        η (Sum.inr 0) ∈ S 0 a := fun hne η hη =>
    mem_edgeSubspace.1 hη _ (ha.exists_weight_ne_zero hne)
  obtain ⟨Λ, Ω, δ, εΛ, -, hΛ, hbot⟩ := exists_triangleFrame_bottom (κ := κ) hU hUs hκ₂.fst
    (fun t ht => by rw [hκ _ (hside t ht.ne)]; exact cornerCoord_fst_lower ht)
    (fun t ht => by rw [hκ _ (hside t ht.ne')]; exact cornerCoord_fst_upper ht)
    (N := GLUA.tangentProjector (Sum.elim c e) w g) (ha.contDiffOn_tangentProjector h.contMDiffOn)
    (fun p hp v => GLUA.tangentProjector_idem ha.smooth_charts ha.tsupport_subset ha.graph_mem
      ha.sum_eq_one hp v) ha.one_le_time ha.eps_pos
    (fun p hp hR => ha.tangentProjector_eq (k := 2) hp hR)
    (fun p hp hR => ha.tangentProjector_eq (k := 0) hp hR)
    (fun p hp hn => ha.tangentProjector_eq (k := 1) hp
      (mem_closedBall_zero_iff.2 hn.le))
    (fun t => ha.mapsTo_edgeSubspace hcl 0 (by simp [closedEdge]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 1 (by simp [closedEdge, ht]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 2 (by simp [closedEdge, ht]))
    (L := fun s => (A s).comp (ContinuousLinearMap.proj (Sum.inr 0)))
    (hA.clm_comp contDiff_const)
    (fun s hs v hv h0 => (eq_component hv).trans (by
      rw [show v (Sum.inr 0) = 0 from (map_eq_zero_iff _ (hAinj s hs)).1 h0, _root_.map_zero]))
    (fun η hη => hA₁ (hend (by simp [oppositeEdge]) η hη))
    (fun η hη => hA₀ (hend (by simp [oppositeEdge]) η hη)) hj hjβ
    (fun v hβ hγ hv => h.corner_eq_zero hw1 v hβ hγ hv)
  obtain ⟨F, O, hF⟩ := ha.exists_coordinates_of_frame
    (fun k a hne => h.le_finrank k a hne) hκ hΛ
  refine ⟨Ω, κ, _, F, O, _, δ, _, hF, fun p hp => ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  show Λ (p.1, p.2) (vertexComponent 0 u) = _
  rw [hbot p.1 p.2 hp]
  simp [endProjection, vertexComponent]

end IsTriangleData

end FloerAnalysis
