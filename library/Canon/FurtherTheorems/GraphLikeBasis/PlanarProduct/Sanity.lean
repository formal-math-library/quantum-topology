/-
Tests of uni-trivalent graphs and of handlebodies over discs with holes.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.TwoLoops
import Canon.FurtherTheorems.GraphLikeBasis.PlanarProduct
import Canon.FurtherTheorems.GraphLikeBasis.Sanity
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.StickTorus
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Topology.DeformationRetract.Sanity
import Canon.WRT.LollipopTree.Sanity

/-!
# Tests for handlebodies round planar graphs

Uni-trivalent graphs: lollipop trees are such graphs, and so is a graph of genus two without a
trunk. In genus zero a vertex, an arc and a tripod in the plane are examples.  The genus is
determined by the graph: a loop in the annulus, with or without a stick, has genus one only.  A
chain with a bivalent vertex and the theta graph in the plane are none.

Products: the bordism is a handlebody of genus `g`.  Examples are the ball over a disc, round a
vertex or round an arc between two points, the solid torus over the annulus, round a loop or round
a loop with a stick that ends in a coloured point, and a handlebody of genus two round two loops and
a stick.  Non-examples are a ball which the graph leaves, one which is raised or reflected, one read
backwards, two points that run opposite ways along the rim, and a single vertex in the annulus,
which does not see the hole.
-/

namespace FurtherTheorems.GraphLikeBasis.PlanarProductSanity

open scoped Manifold ContDiff
open BordismB Set Skein WRT Ball GraphLikeBasis.Sanity

section Graph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ}

/-- Lollipop trees are uni-trivalent graphs. -/
theorem isUniTrivalentGraph_of_isLollipopTree {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (h : IsLollipopTree G loop) : IsUniTrivalentGraph g G := by
  obtain ⟨h1, h2, -, -, ⟨rfl, hV, hE⟩ | ⟨-, h3⟩, -⟩ := h
  exacts [⟨h1, h2, Or.inl ⟨le_rfl, hV, hE⟩⟩, ⟨h1, h2, Or.inr h3⟩]

/-- Link with `FurtherTheorems.GraphLikeBasis.IsUnitrivalentGraph`, which says the same in other words
of a graph with more than one edge. -/
theorem isUniTrivalentGraph_iff {G : StripGraph F nV nE} (h : 1 < nE) :
    IsUniTrivalentGraph g G ↔ IsUnitrivalentGraph G g :=
  and_congr_right fun _ => and_congr_right fun _ => or_congr_left
    (iff_of_false (fun h' => by omega) h.not_ge)

/-- A graph with one edge or none is one in that sense too. -/
theorem isUnitrivalentGraph {G : StripGraph F nV nE} (h : IsUniTrivalentGraph g G) :
    IsUnitrivalentGraph G g :=
  ⟨h.1, h.2.1, h.2.2.imp_left fun h => h.2.2.trans_le h.1⟩

/-- A uni-trivalent graph has one genus only. -/
theorem genus_eq {G : StripGraph F nV nE} {g' : ℕ} (h : IsUniTrivalentGraph g G)
    (h' : IsUniTrivalentGraph g' G) : g = g' := by
  obtain ⟨⟨e⟩, -⟩ := h
  obtain ⟨⟨e'⟩, -⟩ := h'
  exact Nat.succ_injective (((isOfType_interior_discWithHoles g).of_homeomorph
    (e.symm.trans e')).punctureCount_eq (isOfType_interior_discWithHoles g'))

/-- A single vertex in the plane is a uni-trivalent graph of genus zero. -/
theorem isUniTrivalentGraph_vertex : IsUniTrivalentGraph 0 (path 0) :=
  ⟨nonempty_homeomorph_plane, isDeformationRetract_path 0, Or.inl ⟨zero_le_one, rfl, rfl⟩⟩

/-- An arc in the plane is one, with two univalent vertices. -/
theorem isUniTrivalentGraph_arc : IsUniTrivalentGraph 0 (path 1) :=
  ⟨nonempty_homeomorph_plane, isDeformationRetract_path 1, Or.inr (by
    simp only [StripGraph.halfEdges, path]; decide)⟩

/-- A tripod in the plane is one, with three univalent vertices. -/
theorem isUniTrivalentGraph_tripod : IsUniTrivalentGraph 0 tripod :=
  (isUniTrivalentGraph_iff (by norm_num)).2 isUnitrivalentGraph_zero.2.2

/-- A single loop in the annulus is a uni-trivalent graph, of genus one only. -/
theorem isUniTrivalentGraph_ring_iff : IsUniTrivalentGraph g StripGraphExamples.ring ↔ g = 1 := by
  have h := isUniTrivalentGraph_of_isLollipopTree LollipopTreeSanity.isLollipopTree_ring
  exact ⟨fun h' => genus_eq h' h, fun hg => hg ▸ h⟩

/-- A loop with a stick in the annulus is one, of genus one only. -/
theorem isUniTrivalentGraph_stick_iff : IsUniTrivalentGraph g StickGraph.graph ↔ g = 1 := by
  have h := isUniTrivalentGraph_of_isLollipopTree LollipopTreeSanity.isLollipopTree_stick
  exact ⟨fun h' => genus_eq h' h, fun hg => hg ▸ h⟩

/-- Two loops and two points, each point beside another loop, are a uni-trivalent graph of genus two
and no lollipop tree. -/
theorem isUniTrivalentGraph_twoPoint : IsUniTrivalentGraph 2 TwoPointGraph.graph ∧
    ¬ IsLollipopTree TwoPointGraph.graph (![0, 1] : Fin 2 → Fin 7) :=
  ⟨⟨TwoPointTree.all_but_trunk.1, TwoPointTree.all_but_trunk.2.1,
    Or.inr TwoPointTree.all_but_trunk.2.2.2.2.1⟩, LollipopTreeSanity.not_isLollipopTree_twoPoint⟩

/-- A chain of two edges is no uni-trivalent graph: its inner vertex is bivalent. -/
theorem not_isUniTrivalentGraph_path_two : ¬ IsUniTrivalentGraph g (path 2) := by
  have h2 : ((path 2).halfEdges 1).card = 2 := by
    simp only [StripGraph.halfEdges, path]; decide
  rintro ⟨-, -, ⟨-, h, -⟩ | h⟩
  · omega
  · have := h 1; omega

/-- The theta graph in the plane is none: the plane does not retract onto it. -/
theorem not_isUniTrivalentGraph_theta :
    ¬ IsUniTrivalentGraph g (StripGraphExamples.ladder 3 le_rfl) :=
  fun h => not_isUnitrivalentGraph_theta g (isUnitrivalentGraph h)

end Graph

section Product

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

/-- Link with `FurtherTheorems.GraphLikeBasis.IsPlanarHandlebody`, which leaves the genus and the
vertices of the graph free. -/
theorem isPlanarProduct_iff [T2Space F] : IsPlanarProduct g G o point P H κ ↔
    IsUniTrivalentGraph g G ∧ IsPlanarHandlebody G o point P H κ :=
  ⟨fun h => ⟨h.graph, h.isPlanarHandlebody⟩, fun ⟨h2, h⟩ => ⟨h.isEmpty, h2, h.contMDiff,
    h.injective, h.preserves, exists_planarDisc o h2.1 h2.2.1 h.range_eq fun x hx =>
      (h.inside x hx).imp fun _ => And.left, h.inside, h.ends, h.points, h.level, h.directed⟩⟩

/-- The bordism is a handlebody of genus `g`. -/
theorem nonempty_homeomorph_handlebody [T2Space F] (h : IsPlanarProduct g G o point P H κ) :
    Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) :=
  h.nonempty_homeomorph_handlebody

/-- No vertex is bivalent, except that of a single loop. -/
theorem card_halfEdges_ne_two (h : IsPlanarProduct g G o point P H κ) (hV : nV ≠ 1) (v : Fin nV) :
    (G.halfEdges v).card ≠ 2 := by
  rcases h.graph.2.2 with h | h
  · exact absurd h.2.1 hV
  · have := h v
    omega

/-- A ball of radius `r ≥ 1` is a product over a disc with a single vertex at level zero exactly
when the disc of the vertex lies inside, and over no disc with a hole. -/
theorem isPlanarProduct_dot_iff (B : CGP.UnitBall.Model) {r : ℝ} (hr : 1 ≤ r)
    (c : EuclideanSpace ℝ (Fin 2)) (point : Fin 1 → ℕ) :
    IsPlanarProduct g (dot c) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B) (present B r) ↔
        g = 0 ∧ ‖c‖ + 1 / 2 < r := by
  have h0 : IsUniTrivalentGraph 0 (dot c) :=
    ⟨nonempty_homeomorph_plane, isDeformationRetract_dot c, Or.inl ⟨zero_le_one, rfl, rfl⟩⟩
  rw [isPlanarProduct_iff, isPlanarHandlebody_dot_iff B hr]
  exact and_congr_left fun _ => ⟨fun h => genus_eq h h0, fun h => h ▸ h0⟩

/-- The solid torus is a product over the annulus, round a single loop. -/
theorem exists_isPlanarProduct_ring :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      ∀ point, IsPlanarProduct 1 StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ := by
  obtain ⟨o, H, κ, -, h⟩ := exists_isPlanarHandlebody_ring
  exact ⟨o, H, κ, fun point => isPlanarProduct_iff.2 ⟨isUniTrivalentGraph_ring_iff.2 rfl, h point⟩⟩

/-- **The torus with a coloured point.**  The solid torus is a product over the annulus, round a
loop with a stick that ends in a point, which has the colour of the univalent vertex. -/
theorem exists_isPlanarProduct_stick (point : Fin 2 → ℕ) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (P : BandedPoints flatTorusExtended)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ), P.count = 1 ∧
        (∀ i, P.colour i = point 1) ∧ IsPlanarProduct 1 StickGraph.graph o point P H κ := by
  obtain ⟨o, P, H, κ, h1, h2, h, -⟩ := StickTorus.exists_isPlanarHandlebody point
  exact ⟨o, P, H, κ, h1, h2, isPlanarProduct_iff.2 ⟨isUniTrivalentGraph_stick_iff.2 rfl, h⟩⟩

/-- **Genus two.**  A handlebody in the 3-sphere is a product over a disc with two holes, round two
loops and a stick. -/
theorem exists_isPlanarProduct_two_loops :
    ∃ (o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region) (S : ExtendedSurface)
      (H : ExtendedBordismB ExtendedSurface.empty S) (N : ExtendedBordismB S ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ),
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧ ∀ point,
        IsPlanarProduct 2 LollipopTwoGraph.graph o point (BandedPoints.empty S) H κ := by
  obtain ⟨o, S, H, N, j₁, j₂, κ, hG, h⟩ := TwoLoops.exists_isPlanarHandlebody
  exact ⟨o, S, H, N, j₁, j₂, κ, hG, fun point => isPlanarProduct_iff.2
    ⟨isUniTrivalentGraph_of_isLollipopTree LollipopTreeSanity.isLollipopTree_two, h point⟩⟩

/-- The ball is a product over a disc with an arc at level zero, whose two ends are points of the
colour `c`, exactly when the two vertices have this colour. -/
theorem isPlanarProduct_arc_iff (B : CGP.UnitBall.Model) (c : ℕ) (point : Fin 2 → ℕ) :
    IsPlanarProduct 0 BallArc.graph (Manifold.Orientation.euclidean 2) point (BallArc.points c)
      (ball B) (BallArc.presentation B) ↔ ∀ v, point v = c := by
  rw [isPlanarProduct_iff, isPlanarHandlebody_arc_iff]
  exact and_iff_right ⟨nonempty_homeomorph_plane, BallArc.isDeformationRetract_support,
    Or.inr fun v => Or.inr (BallArc.card_halfEdges v)⟩

/-- Two points of the sphere that run opposite ways along the rim of the disc are never the points
of a product. -/
theorem not_isPlanarProduct_opposed (B : CGP.UnitBall.Model)
    (G : StripGraph (EuclideanSpace ℝ (Fin 2)) nV nE)
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (c : Fin 2 → ℕ) :
    ¬ IsPlanarProduct g G o point (SpherePoints.points c) (ball B) (BallArc.presentation B) :=
  fun h => not_isPlanarHandlebody_opposed B G o point c h.isPlanarHandlebody

/-- The raised ball is no product: the graph lies halfway up. -/
theorem isPlanarProduct_raise_iff (B : CGP.UnitBall.Model) (point : Fin 1 → ℕ) (a : ℝ) :
    IsPlanarProduct 0 (dot 0) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B)
      (fun w => ((present B 1 w).1, (present B 1 w).2 + a)) ↔ a = 0 := by
  rw [isPlanarProduct_iff, isPlanarHandlebody_raise_iff]
  exact and_iff_right ((isPlanarProduct_dot_iff B le_rfl 0 point).2 ⟨rfl, by norm_num⟩).graph

/-- The mirror image of the ball is no product: it has the other orientation. -/
theorem not_isPlanarProduct_mirror (B : CGP.UnitBall.Model) (point : Fin 1 → ℕ) :
    ¬ IsPlanarProduct g (dot 0) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B)
      (fun w => ((present B 1 w).1, -(present B 1 w).2)) :=
  fun h => not_isPlanarHandlebody_mirror B point h.isPlanarHandlebody

/-- The ball read backwards, as a bordism from the sphere to nothing, has its boundary on the wrong
side. -/
theorem not_isPlanarProduct_reverse (B : CGP.UnitBall.Model)
    (κ : B.W.reverse.carrier → F × ℝ) :
    ¬ IsPlanarProduct g G o point (BandedPoints.empty ExtendedSurface.empty)
      (⟨B.W.reverse, 0⟩ : ExtendedBordismB SpherePoints.sphereSurface ExtendedSurface.empty) κ :=
  fun h => h.isEmpty.false (Classical.arbitrary _)

/-- Over the annulus no handlebody is a product round a single vertex: the annulus has a hole which
the graph does not see. -/
theorem not_isPlanarProduct_vertex {G : StripGraph RingGraph.region 1 0}
    {o : Manifold.Orientation (𝓡 2) RingGraph.region} {point : Fin 1 → ℕ}
    {κ : H.toBordismB.carrier → RingGraph.region × ℝ} : ¬ IsPlanarProduct g G o point P H κ := by
  intro h
  obtain ⟨-, h, -⟩ := h.graph
  have hs : G.support = G.disc 0 := by
    simp only [StripGraph.support, iUnion_of_empty, union_empty]
    exact iSup_unique (f := G.disc)
  obtain ⟨e, -⟩ := h.nonempty_homotopyEquiv
  obtain ⟨e'⟩ := G.disc_homeomorph 0
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace (Metric.nonempty_closedBall.2 zero_le_one)
  have : ContractibleSpace G.support := ((Homeomorph.setCongr hs).trans e').contractibleSpace
  exact not_contractibleSpace_of_sphere_subset (S := RingGraph.region) (p := 0) (ρ := 2) two_pos
    (fun x hx => by
      have hx : ‖x‖ = 2 := by simpa using hx
      exact ⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩)
    (fun h => by have := h.1; simp at this; linarith) e.symm.contractibleSpace

end Product

end FurtherTheorems.GraphLikeBasis.PlanarProductSanity
