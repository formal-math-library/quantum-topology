import Canon.Geometry.Orbifold.ThreeDim.Node
import Canon.Lemmas.ComplementaryLemmas.Orbifold.SolidTorus
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Suborbifold
import Canon.Lemmas.ComplementaryLemmas.Pinching.StripNode

namespace ComplementaryLemmas.OrbifoldNode.Tests

open Set Metric ComplementaryLemmas ComplementaryLemmas.Pinching ComplementaryLemmas.OrbifoldProduct

universe u

variable {X : Type u} [TopologicalSpace X] {A : OrbifoldWithBoundary 3 X} {T : Set X}

/-- The boundary of the quadrilateral orbifold times an interval consists of the top and the
bottom. -/
theorem mem_boundary_slab {x : Slab} : x ∈ boundary Slab.orbifold ↔ x.2 ∈ Slab.ends :=
  Slab.mem_boundary

/-- A suborbifold that is presented in some coordinates is presented in all others. -/
theorem isPresentedBy_preimage {M : Type*} [TopologicalSpace M]
    {c : OrbifoldChart (continuousGroupoid M) T} {L : Set (EuclideanHalfSpace 3)} {Q : Set M}
    (h : IsPresentedBy A c L Q) (σ : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3) :
    IsPresentedBy A c (σ ⁻¹' L) Q := by
  refine ⟨fun x hx => ?_, h.2⟩
  obtain ⟨d, hd, ⟨y, hy⟩, hT⟩ := h.1 x hx
  let φ : TopologicalSpace.Opens.comap ⟨σ, σ.continuous⟩ d.source ≃ₜ d.source :=
    σ.subtype fun _ => Iff.rfl
  exact ⟨_, Suborbifold.isChart_changeChart hd φ, ⟨φ.symm y,
    (congrArg d.proj (φ.apply_symm_apply y)).trans hy⟩, congrArg (φ ⁻¹' ·) hT⟩

/-- A suborbifold that is the quotient of a compact space is compact. -/
theorem isCompact_of_isPresentedBy {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {c : OrbifoldChart (continuousGroupoid M) T} {L : Set (EuclideanHalfSpace 3)} {Q : Set M}
    (h : IsPresentedBy A c L Q) : IsCompact T := by
  obtain ⟨-, h1, h2, -⟩ := h
  have h3 : CompactSpace c.source := isCompact_iff_compactSpace.1 (by
    rw [h1]
    exact isCompact_univ)
  rw [← Subtype.range_coe (s := T), ← image_univ, ← h2.range_eq]
  exact (isCompact_range c.continuous_proj).image continuous_subtype_val

/-- A suborbifold that is the quotient of a connected space is connected. -/
theorem isConnected_of_isPresentedBy {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {c : OrbifoldChart (continuousGroupoid M) T} {L : Set (EuclideanHalfSpace 3)} {Q : Set M}
    (h : IsPresentedBy A c L Q) : IsConnected T := by
  obtain ⟨-, h1, h2, -⟩ := h
  have h3 : ConnectedSpace c.source := isConnected_iff_connectedSpace.1 (by
    rw [h1]
    exact isConnected_univ)
  rw [← Subtype.range_coe (s := T), ← image_univ, ← h2.range_eq]
  exact (isConnected_range c.continuous_proj).image _ continuous_subtype_val.continuousOn

/-- Nodes are compact. -/
theorem isCompact_of_isNode (h : IsNode A T) : IsCompact T := by
  rcases h with ⟨-, c, h⟩ | ⟨-, c, h⟩ | ⟨k, -, c, h⟩
  · exact isCompact_of_isPresentedBy h
  · exact isCompact_of_isPresentedBy h
  · have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    exact isCompact_of_isPresentedBy h

/-- Nodes are connected. -/
theorem isConnected_of_isNode (h : IsNode A T) : IsConnected T := by
  rcases h with ⟨-, c, h⟩ | ⟨-, c, h⟩ | ⟨k, -, c, h⟩
  · exact isConnected_of_isPresentedBy h
  · exact isConnected_of_isPresentedBy h
  · have := isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩).isConnected
    exact isConnected_of_isPresentedBy h

/-- Nodes meet the boundary. -/
theorem nonempty_inter_boundary_of_isNode (h : IsNode A T) : (T ∩ boundary A).Nonempty := by
  rcases h with ⟨-, c, -, h1, -, h3⟩ | ⟨-, c, -, h1, -, h3⟩ | ⟨k, -, c, -, h1, -, h3⟩
  · exact ⟨_, (c.proj ⟨1, by rw [h1]; trivial⟩).2, (h3 _).2.2 trivial⟩
  · exact ⟨_, (c.proj ⟨(0, 1), by rw [h1]; trivial⟩).2, (h3 _).2.2 (Or.inl rfl)⟩
  · exact ⟨_, (c.proj ⟨(⟨1, by simp⟩, 1), by rw [h1]; trivial⟩).2, (h3 _).2.2 ⟨norm_one, by simp⟩⟩

/-- **The segment times the interval is a node** of the quadrilateral orbifold times an interval: a
two-suborbifold that joins two opposite mirrors. -/
theorem isNode_strip : IsNode Slab.orbifold Slab.strip :=
  Slab.isNode_strip

/-- A suborbifold of a manifold is presented by a homeomorphism with a manifold. -/
theorem isPresentedBy_freeChart {M : Type} [TopologicalSpace M] (h : M ≃ₜ T)
    {L : Set (EuclideanHalfSpace 3)} {Q : Set M} (hL : ∀ x ∈ T, ∃ d, A.IsChart d ∧
      x ∈ range d.proj ∧ d.proj ⁻¹' T = {y : d.source | (y : EuclideanHalfSpace 3) ∈ L})
    (hA : ∀ x, A.isotropyGroup x = ⊥) (hQ : ∀ y, (h y : X) ∈ boundary A ↔ y ∈ Q) :
    IsPresentedBy A (FreeChart.freeChart ⊤ (topHomeo.trans h)
      (topHomeo.trans h).isOpenEmbedding) L Q := by
  refine ⟨hL, rfl, (topHomeo.trans h).surjective, fun y => ⟨?_, hQ y⟩⟩
  have h1 : (FreeChart.freeChart ⊤ _ (topHomeo.trans h).isOpenEmbedding).isotropy y = ⊥ :=
    FreeChart.isotropy_freeChart _
  rw [h1, hA]
  exact ⟨MulEquiv.ofUnique⟩

/-- The boundary of the solid torus. -/
theorem boundary_solidTorus : boundary SolidTorus.orbifold = SolidTorus.boundary :=
  ext fun x => exists_height_eq_zero_iff _ _ x

/-- **The longitude of the solid torus is a node**: it lies on the boundary and does not bound a
disc. -/
theorem isNode_longitude : IsNode SolidTorus.orbifold SolidTorus.longitude := by
  have hsub : SolidTorus.longitude ⊆ boundary SolidTorus.orbifold := fun x hx => by
    rw [boundary_solidTorus]
    show ‖x.2.1‖ = 1
    rw [show x.2 = SolidTorus.one from hx]
    exact norm_one
  refine Or.inl ⟨fun D c hc hlin x hx hD => ?_, _, isPresentedBy_freeChart SolidTorus.longitudeHomeo
    (fun x hx => SolidTorus.exists_isChart_longitude hx) (isotropyGroup_boundedAtlas _ _)
    fun y => iff_of_true (hsub (SolidTorus.longitudeHomeo y).2) trivial⟩
  obtain ⟨-, h1, -, h3⟩ := hc
  refine SolidTorus.false_of_disc c h1 (fun y => (h3 y).1) hlin fun y hy => ?_
  exact (connectedComponentIn_subset _ _ (hD.subset ⟨(c.proj y).2, (h3 y).2.2 hy⟩)).1

/-- The meridian disc is a suborbifold of the solid torus. -/
theorem isPresentedBy_disc : IsPresentedBy SolidTorus.orbifold (FreeChart.freeChart ⊤
    (topHomeo.trans SolidTorus.discHomeo) (topHomeo.trans SolidTorus.discHomeo).isOpenEmbedding)
    {y | y.1 1 = 0} {z | ‖(z : ℂ)‖ = 1} :=
  isPresentedBy_freeChart SolidTorus.discHomeo (fun x hx =>
    (SolidTorus.exists_isChart_disc hx).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (isotropyGroup_boundedAtlas _ _) fun y => by
      rw [boundary_solidTorus]
      exact Iff.rfl

/-- The meridian of the solid torus is a suborbifold of the boundary. -/
theorem isPresentedBy_meridian : IsPresentedBy SolidTorus.orbifold (FreeChart.freeChart ⊤
    (topHomeo.trans SolidTorus.meridianHomeo)
    (topHomeo.trans SolidTorus.meridianHomeo).isOpenEmbedding)
    {y | y.1 0 = 0 ∧ y.1 1 = 0} univ :=
  isPresentedBy_freeChart SolidTorus.meridianHomeo (fun x hx =>
    (SolidTorus.exists_isChart_disc (x := x) hx.1).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
    (isotropyGroup_boundedAtlas _ _) fun y => by
      rw [boundary_solidTorus]
      exact iff_of_true (SolidTorus.meridianHomeo y).2.2 trivial

/-- **The meridian of the solid torus is not a node**: it bounds a disc. -/
theorem not_isNode_meridian : ¬ IsNode SolidTorus.orbifold SolidTorus.meridian := by
  have hsub : SolidTorus.meridian ⊆ boundary SolidTorus.orbifold := fun x hx => by
    rw [boundary_solidTorus]
    exact hx.2
  rintro (⟨h, -⟩ | ⟨-, c, h⟩ | ⟨k, -, c, h⟩)
  · have h1 : SolidTorus.meridian ∩ boundary SolidTorus.orbifold = SolidTorus.meridian :=
      inter_eq_left.2 hsub
    have h2 : (SolidTorus.meridianHomeo 1 : SolidTorus.Loop × SolidTorus.Disc) ∈
        SolidTorus.meridian := (SolidTorus.meridianHomeo 1).2
    refine h _ _ isPresentedBy_disc (fun g hg => ⟨1, fun z => ?_⟩) _ ⟨h2, hsub h2⟩ ?_
    · rw [Subgroup.mem_bot.1 hg]
      rfl
    · rw [h1, (isConnected_of_isPresentedBy isPresentedBy_meridian).isPreconnected
        |>.connectedComponentIn h2, boundary_solidTorus]
      rfl
  · obtain ⟨-, h1, -, h3⟩ := h
    let y : c.source := ⟨(⟨1 / 2, by norm_num, by norm_num⟩, 1), by rw [h1]; trivial⟩
    rcases (h3 y).2.1 (hsub (c.proj y).2) with h4 | h4
    · have h5 : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h4
      norm_num at h5
    · have h5 : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h4
      norm_num at h5
  · obtain ⟨-, h1, -, h3⟩ := h
    let y : c.source := ⟨(⟨0, mem_closedBall_self zero_le_one⟩, 1), by rw [h1]; trivial⟩
    have h4 := ((h3 y).2.1 (hsub (c.proj y).2)).1
    have h5 : ‖(0 : ℂ)‖ = 1 := h4
    norm_num at h5

end ComplementaryLemmas.OrbifoldNode.Tests
