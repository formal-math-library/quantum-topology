/-
Tests of uni-trivalent graphs, of handlebodies over discs with holes and of graph-like vectors.
-/
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.FurtherTheory.PointStateSpace.Profiles
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallVertex
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedGraphLike
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ParallelStrands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedHandlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.StickGraph
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum
import Canon.Lemmas.WRT.LollipopTrunkless
import Canon.Lemmas.WRT.PointStateSpace.SkeinVectorTwo
import Canon.FurtherTheorems.GraphLikeBasis
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.BallArc
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.FlatRings
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.RingVectors
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.StickTorus
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.TreeVectors
import Canon.WRT.BandedPoints.Sanity
import Canon.WRT.LollipopTree.Sanity

/-!
# Tests for the graph-like vectors of surfaces with coloured points

Uni-trivalent graphs: lollipop trees are examples, and in genus zero, where there are no lollipop
trees, a single vertex, an arc and a tripod in the plane.  Two loops with a point beside each of
them are one of genus two without a trunk.  Non-examples are a chain with a bivalent vertex, a theta
graph whose holes are filled, and in genus zero a loop with a stick, whose surface has a hole.

Handlebodies over discs with holes: the banded points are the ends of the graph and have the colours
of their vertices.  Examples are the ball over a disc with a vertex or with an arc between two
points, and the solid torus over the annulus without points and with one.  Non-examples are a graph
that leaves the ball, a ball which is raised or reflected, and two points that run opposite ways
along the rim.

Graph-like vectors: each small colouring of a lollipop tree has exactly one, other colourings and a
loop that is counted twice have none.  Without circles round the holes it is the vector of the
coloured graph times `(1 - A²) ^ (-⌊(-e + ∑ c_i) / 2⌋)`, where `2 e` is the colour of the trunk and
`2 c_i` that of a stick.  Without coloured points these are the vectors of the graph-like elements
of the skein module.  The ball has its own vector, and none when it is raised.  At odd `p ≥ 5` the
loops coloured zero and one have independent vectors, that of the solid torus and
`(1 - A²)⁻¹ (2 + z)` times it.  For the ball with an arc coloured one it is a flat band, which is
not zero at `p = 3`.

The formula, for all colours: for two loops on sticks it is that of the source when the flat tangles
with `k` circles count `x ^ k`, and for an arc coloured two it has the turnbacks of the Jones–Wenzl
idempotent.  For the solid torus at `p = 2`, where links that are not empty have no vector, the loop
coloured `a` gives `(2 (1 - A²)⁻¹) ^ a` times its vector.  At `p = 3`, where all links in it pair to
`1` with the other solid torus, it gives a vector that pairs to `(3 (1 - A²)⁻¹) ^ a`.  The circles
lie above the graph.
-/

namespace FurtherTheorems.GraphLikeBasis.Sanity

open scoped Manifold
open Set Skein WRT

section Unitrivalent

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ}

/-- Lollipop trees are uni-trivalent graphs of their genus. -/
theorem isUnitrivalentGraph_of_isLollipopTree {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
    (h : IsLollipopTree G loop) : IsUnitrivalentGraph G g :=
  ⟨h.1, h.2.1, h.2.2.2.2.1.imp (fun h => h.2.2.le) fun h => h.2⟩

/-- In genus zero a single vertex, an arc and a tripod in the plane are uni-trivalent graphs, for
the sphere without points and with two and three points. -/
theorem isUnitrivalentGraph_zero : IsUnitrivalentGraph (path 0) 0 ∧
    IsUnitrivalentGraph (path 1) 0 ∧ IsUnitrivalentGraph tripod 0 :=
  ⟨⟨nonempty_homeomorph_plane, isDeformationRetract_path 0, Or.inl zero_le_one⟩,
    ⟨nonempty_homeomorph_plane, isDeformationRetract_path 1, Or.inl le_rfl⟩,
    nonempty_homeomorph_plane, isDeformationRetract_tripod, Or.inr (by
      simp only [StripGraph.halfEdges, tripod]; decide)⟩

/-- In genus one a single loop in the annulus is one, and so is a loop with a stick. -/
theorem isUnitrivalentGraph_one :
    IsUnitrivalentGraph StripGraphExamples.ring 1 ∧ IsUnitrivalentGraph StickGraph.graph 1 :=
  ⟨isUnitrivalentGraph_of_isLollipopTree LollipopTreeSanity.isLollipopTree_ring,
    isUnitrivalentGraph_of_isLollipopTree LollipopTreeSanity.isLollipopTree_stick⟩

/-- A uni-trivalent graph of genus two that is no lollipop tree: two loops with a point beside each
of them. -/
theorem isUnitrivalentGraph_two : IsUnitrivalentGraph TwoPointGraph.graph 2 ∧
    ¬ IsLollipopTree TwoPointGraph.graph (![0, 1] : Fin 2 → Fin 7) :=
  ⟨⟨TwicePuncturedPlane.nonempty_homeomorph_region, TwoPointGraph.isDeformationRetract_support,
    Or.inr TwoPointTree.all_but_trunk.2.2.2.2.1⟩, TwoPointTree.not_isLollipopTree⟩

/-- The tripod is no lollipop tree: no trunk parts its three points from the loops, of which there
are none. -/
theorem not_isLollipopTree_tripod (loop : Fin 0 → Fin 3) : ¬ IsLollipopTree tripod loop := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 : ∀ e : Fin 3, (tripod.halfEdges (tripod.ends e true)).card = 1 := by
    simp only [StripGraph.halfEdges, tripod]; decide
  obtain ⟨e, U, hU, -, hu⟩ := h ⟨_, h1 0⟩
  have h2 := fun e' => (hU e').2.mt fun h => hu _ (h1 e') (h.1 (by
    by_contra h0
    exact (hU e).1 (iff_of_false h0 (hu _ (h1 e))) rfl))
  exact h2 (e + 1) (by simp)

/-- A chain of two edges is no uni-trivalent graph: its inner vertex is bivalent. -/
theorem not_isUnitrivalentGraph_path_two (g : ℕ) : ¬ IsUnitrivalentGraph (path 2) g := by
  have h2 : ((path 2).halfEdges 1).card = 2 := by
    simp only [StripGraph.halfEdges, path]; decide
  rintro ⟨-, -, h | h⟩
  · omega
  · have := h 1; omega

/-- In genus zero the surface is contractible. -/
theorem contractibleSpace {G : StripGraph F nV nE} (h : IsUnitrivalentGraph G 0) :
    ContractibleSpace F :=
  (h.1.some.trans nonempty_homeomorph_plane.some.symm).contractibleSpace

/-- A uni-trivalent graph in a contractible surface is contractible. -/
theorem contractibleSpace_support [ContractibleSpace F] {G : StripGraph F nV nE}
    (h : IsUnitrivalentGraph G g) : ContractibleSpace G.support := by
  obtain ⟨-, ⟨r, hr, ⟨H⟩⟩, -⟩ := h
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  convert ((id_nullhomotopic F).comp_left ⟨Subtype.val, continuous_subtype_val⟩).comp_right
    (⟨fun x => ⟨r x, hr x⟩, by fun_prop⟩ : C(F, G.support))
  ext x
  exact (by simpa using (H.eq_fst 1 x.2).symm)

/-- A theta graph in the plane is no uni-trivalent graph of any genus: its holes are filled. -/
theorem not_isUnitrivalentGraph_theta (g : ℕ) :
    ¬ IsUnitrivalentGraph (StripGraphExamples.ladder 3 le_rfl) g := by
  intro h
  refine not_contractibleSpace_of_sphere_subset (p := !₂[0, 2]) (ρ := 2) two_pos (fun x hx => ?_)
    ?_ (contractibleSpace_support h)
  · have hx : (x 0) ^ 2 + (x 1 - 2) ^ 2 = 2 ^ 2 := by
      rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity)
        zero_le_two, Fin.sum_univ_two] at hx
      simpa using hx
    rcases le_total (x 0) (-1) with h0 | h0
    · refine Or.inl (mem_iUnion.2 ⟨0, ⟨?_, h0⟩, ?_, ?_⟩) <;> simp <;> nlinarith
    rcases le_total 1 (x 0) with h1 | h1
    · refine Or.inl (mem_iUnion.2 ⟨1, ⟨h1, ?_⟩, ?_, ?_⟩) <;> simp <;> nlinarith
    rcases le_total (x 1) 2 with h2 | h2
    · refine Or.inr (mem_iUnion.2 ⟨0, ((x 0 + 1) / 2, x 1), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩)
      · simp; linarith
      · simp; linarith
      · simp; nlinarith
      · simp; nlinarith
      · ext i; fin_cases i <;> simp [StripGraphExamples.ladder]; ring
    · refine Or.inr (mem_iUnion.2 ⟨1, ((x 0 + 1) / 2, x 1 - 4), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩)
      · simp; linarith
      · simp; linarith
      · simp; nlinarith
      · simp; nlinarith
      · ext i; fin_cases i <;> simp [StripGraphExamples.ladder]; ring
  · simp only [StripGraph.support, StripGraphExamples.ladder, mem_union, mem_iUnion, not_or,
      not_exists]
    refine ⟨fun v => ?_, fun e => ?_⟩
    · fin_cases v <;> simp [LadderGraph.side, LadderGraph.box]
    · rintro ⟨q, hq, h⟩
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
      obtain ⟨-, h2, h3⟩ := hq
      fin_cases e <;> simp at h1 <;> linarith

/-- A loop with a stick in the annulus has not genus zero. -/
theorem not_isUnitrivalentGraph_stick : ¬ IsUnitrivalentGraph StickGraph.graph 0 := fun h =>
  not_contractibleSpace_of_sphere_subset (S := RingGraph.region) (p := 0) (ρ := 2) two_pos
    (fun x hx => by
      have hx : ‖x‖ = 2 := by simpa using hx
      exact ⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩)
    (fun h => by have := h.1; simp at this; linarith) (contractibleSpace (F := RingGraph.region) h)

end Unitrivalent

section PlanarHandlebody

open scoped ContDiff
open BordismB Ball

/-- The banded points of a handlebody over a disc with holes are the ends of the graph, one for each
univalent vertex, and have the colours of these vertices. -/
theorem exists_equiv_pointEnds {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}
    {G : Skein.StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
    {κ : H.toBordismB.carrier → F × ℝ} (h : IsPlanarHandlebody G o point P H κ) :
    ∃ φ : Fin P.count ≃ {v // (G.halfEdges v).card = 1}, ∀ i, point (φ i) = P.colour i := by
  have hmem : ∀ b : Bool, ∀ t ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun b t ht => by
    cases b <;> simp [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  choose e he hcol ε hε hstrip using h.ends
  have hcard : ∀ i, (G.halfEdges (G.ends (e i).1 (e i).2)).card = 1 := fun i =>
    (Finset.mem_filter.1 (he i)).2
  have hzero : ∀ i, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip (e i).1 (if (e i).2 then 1 else 0, 0), 0) := fun i => by
    simpa using hstrip i 0 h0
  have hinj : ∀ {h h' : Fin nE × Bool}, G.strip h.1 (if h.2 then 1 else 0, 0) =
      G.strip h'.1 (if h'.2 then 1 else 0, 0) → h = h' := fun {h h'} heq => by
    obtain ⟨h1, h2⟩ := G.strip_injective _ _ _ (hmem _ 0 h0) _ (hmem _ 0 h0) heq
    refine Prod.ext h1 ?_
    have h3 := congrArg Prod.fst h2
    cases hb : h.2 <;> cases hb' : h'.2 <;> simp_all
  refine ⟨Equiv.ofBijective (fun i => ⟨_, hcard i⟩) ⟨fun i j hij => ?_, fun ⟨v, hv⟩ => ?_⟩, hcol⟩
  · have h1 : G.ends (e i).1 (e i).2 = G.ends (e j).1 (e j).2 := congrArg Subtype.val hij
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard i)
    have h2 : e i = e j := by
      have hi : e i ∈ G.halfEdges (G.ends (e i).1 (e i).2) := Finset.mem_filter.2 ⟨by simp, rfl⟩
      have hj : e j ∈ G.halfEdges (G.ends (e i).1 (e i).2) :=
        Finset.mem_filter.2 ⟨by simp, h1.symm⟩
      rw [ha, Finset.mem_singleton] at hi hj
      rw [hi, hj]
    have h3 := h.injective ((hzero i).trans (h2 ▸ (hzero j).symm))
    exact (P.interval_injective i j 0 h0 0 h0
      (Prod.mk.inj (H.toBordismB.injective_outCollar h3)).2).1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hv
    have hav : G.ends a.1 a.2 = v := by
      have : a ∈ G.halfEdges v := by simp [ha]
      exact (Finset.mem_filter.1 this).2
    obtain ⟨i, hi⟩ := h.points a (Finset.mem_filter.2 ⟨by simp, by rw [hav, hv]⟩)
    refine ⟨i, Subtype.ext ?_⟩
    have h4 := hinj (Prod.mk.inj ((hzero i).symm.trans hi)).1
    show G.ends (e i).1 (e i).2 = v
    rw [h4, hav]

/-- Such a product is a handlebody, of genus the number of holes of the disc, and `S` is its
boundary. -/
theorem exists_homeomorph_handlebody {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}
    {G : Skein.StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
    {κ : H.toBordismB.carrier → F × ℝ} (h : IsPlanarHandlebody G o point P H κ) :
    (∃ g, Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) ∧
    (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier =
      range fun x => H.toBordismB.outCollar (Manifold.halfLineMk 0, x) := by
  refine ⟨?_, subset_antisymm ?_ ?_⟩
  · obtain ⟨g, ⟨e⟩⟩ := h.holes
    obtain ⟨ρ, hρ, hr, hc, hd⟩ := h.range_eq
    exact ⟨g, ⟨e⟩, nonempty_homeomorph_roundedHandlebody o
      ((Checks.Handlebody.isOfType_interior_discWithHoles g).of_homeomorph e.symm) hρ hc hd
      h.contMDiff.continuous h.injective hr⟩
  · have := h.isEmpty
    rw [H.toBordismB.boundary_eq]
    rintro _ (⟨⟨t, x⟩, -, -⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    · exact isEmptyElim x
    · exact ⟨x, congrArg (fun s => H.toBordismB.outCollar (s, x))
        (ht ▸ Manifold.halfLineMk_coord t)⟩
  · rw [H.toBordismB.boundary_eq]
    rintro _ ⟨x, rfl⟩
    exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- A theta graph in the plane is the graph of no such product over a disc: its holes are
filled. -/
theorem not_isPlanarHandlebody_theta (B : CGP.UnitBall.Model) (r : ℝ) (point : Fin 2 → ℕ) :
    ¬ IsPlanarHandlebody (StripGraphExamples.ladder 3 le_rfl) (Manifold.Orientation.euclidean 2)
      point (BandedPoints.empty SpherePoints.sphereSurface) (ball B) (present B r) := fun h =>
  not_isUnitrivalentGraph_theta _ ⟨h.holes.choose_spec, h.retract, Or.inr (by
    simp only [StripGraph.halfEdges, StripGraphExamples.ladder]; decide)⟩

/-- A ball of radius `r ≥ 1` is a product over a disc with a single vertex at level zero, exactly
when the disc of the vertex lies inside. -/
theorem isPlanarHandlebody_dot_iff (B : CGP.UnitBall.Model) {r : ℝ} (hr : 1 ≤ r)
    (c : EuclideanSpace ℝ (Fin 2)) (point : Fin 1 → ℕ) :
    IsPlanarHandlebody (dot c) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B) (present B r) ↔
        ‖c‖ + 1 / 2 < r := by
  have hr0 : 0 < r := by linarith
  constructor
  · intro h
    by_contra hc
    have hc0 : 0 < ‖c‖ := by linarith
    have hn : ‖(1 + 1 / (2 * ‖c‖)) • c‖ = ‖c‖ + 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    obtain ⟨y, hy, hb⟩ := h.inside ((1 + 1 / (2 * ‖c‖)) • c) (by
      rw [pointSurface_dot, mem_closedBall_iff_norm, add_smul, one_smul, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
      exact le_rfl)
    have h1 := norm_sq_present_le B r y
    have h2 := (mem_boundary_iff_present B hr0 y).2
    rw [hy, hn] at h1 h2
    obtain ⟨i, -⟩ := hb (h2 (by nlinarith))
    exact i.elim0
  · intro hc
    exact {
      contMDiff := contMDiff_present B r
      injective := injective_present B hr0
      preserves := preserves_present B hr0
      range_eq := range_present B hr0
      inside := fun x hx => by
        rw [pointSurface_dot, mem_closedBall_iff_norm] at hx
        obtain ⟨y, hy, h⟩ := exists_present_eq_of_lt B hr0 (q := (x, 0)) (by
          simp only
          nlinarith [norm_le_norm_add_norm_sub' x c, norm_nonneg x])
        exact ⟨y, h, fun hb => absurd hb hy⟩
      ends := fun i => i.elim0
      points := fun h => h.1.elim0
      level := ⟨1, one_pos, fun i => i.elim0⟩
      directed := fun i => i.elim0
      isEmpty := inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier)
      holes := ⟨0, nonempty_homeomorph_plane⟩
      retract := isDeformationRetract_dot c }

/-- The raised ball is no such product: the graph lies halfway up. -/
theorem isPlanarHandlebody_raise_iff (B : CGP.UnitBall.Model) (point : Fin 1 → ℕ) (a : ℝ) :
    IsPlanarHandlebody (dot 0) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B)
      (fun w => ((present B 1 w).1, (present B 1 w).2 + a)) ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨ρ, -, hρ, -⟩ := h.range_eq
    have hmem : ∀ t : ℝ, t ^ 2 ≤ ρ 0 ↔ (t - a) ^ 2 ≤ 1 := fun t => by
      have h1 : ((0, t) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
          range (fun w => ((present B 1 w).1, (present B 1 w).2 + a)) ↔ t ^ 2 ≤ ρ 0 := by
        rw [hρ]
        rfl
      rw [← h1]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨h2, h3⟩ := Prod.mk.inj hw
        have h4 := norm_sq_present_le B 1 w
        rw [h2, norm_zero] at h4
        rw [← h3, add_sub_cancel_right]
        linarith
      · intro ht
        obtain ⟨w, hw⟩ := exists_present_eq B one_pos (q := (0, t - a)) (by simpa using ht)
        exact ⟨w, by simp only [hw, sub_add_cancel]⟩
    have h1 := (hmem (-(a + 1))).1 (by rw [neg_sq]; exact (hmem _).2 (by ring_nf; exact le_rfl))
    have h2 := (hmem (-(a - 1))).1 (by rw [neg_sq]; exact (hmem _).2 (by ring_nf; exact le_rfl))
    nlinarith
  · rintro rfl
    simpa using (isPlanarHandlebody_dot_iff B le_rfl 0 point).2 (by norm_num)

/-- The mirror image of the ball is no such product. -/
theorem not_isPlanarHandlebody_mirror (B : CGP.UnitBall.Model) (point : Fin 1 → ℕ) :
    ¬ IsPlanarHandlebody (dot 0) (Manifold.Orientation.euclidean 2) point
      (BandedPoints.empty SpherePoints.sphereSurface) (ball B)
      (fun w => ((present B 1 w).1, -(present B 1 w).2)) := by
  intro h
  let w := B.σ (0, 0, 0)
  have h1 := (Skein.preserves_heightMirror (Manifold.Orientation.euclidean 2) _).comp
    (preserves_present B one_pos w) (Skein.contMDiff_heightMirror.mdifferentiableAt (by simp))
    ((contMDiff_present B 1).mdifferentiableAt (by simp))
  exact (h.preserves w).not_neg h1

/-- The solid torus is a product over the annulus with the loop of the lollipop tree at level
zero. -/
theorem exists_isPlanarHandlebody_ring :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) ∧
      ∀ point, IsPlanarHandlebody StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ := by
  obtain ⟨o, H, κ, -, -, -, hκ, hH, -⟩ := SolidTorus.exists_isPlanarHandlebody_ring
  exact ⟨o, H, κ, hH, hκ⟩

/-- The solid torus with one coloured point on its boundary is a product over the annulus with the
loop on a stick, which ends in the point. -/
theorem exists_isPlanarHandlebody_stick (point : Fin 2 → ℕ) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region) (P : BandedPoints flatTorusExtended)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      P.count = 1 ∧ (∀ i, P.colour i = point 1) ∧
        IsPlanarHandlebody StickGraph.graph o point P H κ ∧
        Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) :=
  StickTorus.exists_isPlanarHandlebody point

end PlanarHandlebody

section LollipopVectors

open scoped ContDiff
open BordismB

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g p : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ} {A : ℂˣ}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S}

/-- **Existence and uniqueness.**  In a handlebody over the disc of a lollipop tree every small
colouring has a graph-like vector, and only one where links in closed 3-manifolds have unique
values. -/
theorem exists_isGraphLikeVector_of_isLollipopTree [T2Space F] [IsManifold (𝓡 2) ∞ F]
    {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {κ : H.toBordismB.carrier → F × ℝ}
    (hG : IsLollipopTree G loop) (hκ : IsPlanarHandlebody G o point P H κ)
    (hσ : σ ∈ lollipopColourings G loop p point) :
    ∃ v : PointStateSpace p A P, IsGraphLikeVector G loop o point H κ σ v ∧
      (HasUniqueValues p A → ∀ v' : PointStateSpace p A P,
        IsGraphLikeVector G loop o point H κ σ v' → v' = v) := by
  obtain ⟨v, hv⟩ := exists_isFlatGraphVector (Or.inl hG) hκ.isFlatPresentation hσ A
  exact ⟨v, ⟨Or.inl hG, hκ, hσ, hv⟩, fun hu v' hv' =>
    IsFlatGraphVector.unique hu (Or.inl hG) hκ.isFlatPresentation hσ hv'.eq_sum hv⟩

/-- **The power of `1 - A²`.**  Two loops coloured `a` and `b` on sticks `2 a` and `2 b` have no
circles round their holes.  With a trunk `2 e` to a point their vector is that of the coloured graph
times the power `-⌊(a + b - e) / 2⌋` of `1 - A²`. -/
theorem isFlatGraphVector_trunk_iff {κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ}
    (a b e : ℕ) (v : PointStateSpace p A P) :
    IsFlatGraphVector TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) H κ
        ![a, b, 2 * a, 2 * b, 2 * e] v ↔
      ∃ u, IsFlatGraphVector TrunkGraph.graph (Fin.elim0 : Fin 0 → Fin 5) H κ
          ![a, b, 2 * a, 2 * b, 2 * e] u ∧
        v = (1 - (A : ℂ) ^ 2)⁻¹ ^ ((a + b - e) / 2) • u := by
  have h := stickColour_trunk ![a, b, 2 * a, 2 * b, 2 * e]
  refine (isGraphLikeVector_iff_smul (fun i => by rw [h]; fin_cases i <;> rfl) v).trans ?_
  simp [IsFlatGraphVector, relLollipopFactor, LollipopTreeSanity.trunkHalf_values.2.1, h]

/-- So it is for the graph-like vectors of these colourings when they are small. -/
theorem isGraphLikeVector_trunk_iff {o : Manifold.Orientation (𝓡 2) TwicePuncturedPlane.region}
    {κ : H.toBordismB.carrier → TwicePuncturedPlane.region × ℝ} {point : Fin 4 → ℕ}
    (hκ : IsPlanarHandlebody TrunkGraph.graph o point P H κ) {a b e : ℕ}
    (hσ : ![a, b, 2 * a, 2 * b, 2 * e] ∈
      lollipopColourings TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) p point)
    (v : PointStateSpace p A P) :
    IsGraphLikeVector TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) o point H κ
        ![a, b, 2 * a, 2 * b, 2 * e] v ↔
      ∃ u, IsFlatGraphVector TrunkGraph.graph (Fin.elim0 : Fin 0 → Fin 5) H κ
          ![a, b, 2 * a, 2 * b, 2 * e] u ∧
        v = (1 - (A : ℂ) ^ 2)⁻¹ ^ ((a + b - e) / 2) • u := by
  rw [isGraphLikeVector_iff, isFlatGraphVector_trunk_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨Or.inl LollipopTreeSanity.isLollipopTree_trunk, hκ, hσ, h⟩⟩

/-- For one loop coloured `c` on a stick `2 c` to a point, which is also the trunk, the vector is
that of the coloured graph. -/
theorem isFlatGraphVector_stick_iff {κ : H.toBordismB.carrier → RingGraph.region × ℝ} (c : ℕ)
    (v : PointStateSpace p A P) :
    IsFlatGraphVector StickGraph.graph (![0] : Fin 1 → Fin 2) H κ ![c, 2 * c] v ↔
      IsFlatGraphVector StickGraph.graph (Fin.elim0 : Fin 0 → Fin 2) H κ ![c, 2 * c] v := by
  refine (isGraphLikeVector_iff_smul (fun i => by
    rw [LollipopTreeSanity.stickColour_stick]; fin_cases i; rfl) v).trans ?_
  simp [IsFlatGraphVector, relLollipopFactor, LollipopTreeSanity.trunkHalf_values.1,
    LollipopTreeSanity.stickColour_stick]

/-- **The formula for two loops** on sticks `2 c` with a trunk `2 e`: if a flat tangle of parallel
strands with `k` circles counts `x ^ k` and the others count zero, then the sum is
`(1 - A²) ^ (-∑ b_i - ⌊(-e + ∑ c_i) / 2⌋) (2 + x) ^ (b₁ + b₂)`. -/
theorem graphLikeSum_trunk (A : ℂˣ) (x : ℂ) (b c : Fin 2 → ℕ) (e : ℕ) :
    graphLikeSum TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) A
      ![c 0 + b 0, c 1 + b 1, 2 * c 0, 2 * c 1, 2 * e]
      (fun D s => open Classical in
        if D = fun _ => TemperleyLiebB.Diagram.id _ then x ^ s.card else 0) =
      (1 - (A : ℂ) ^ 2)⁻¹ ^ (b 0 + b 1 + (c 0 + c 1 - e) / 2) * (2 + x) ^ (b 0 + b 1) := by
  have hs := stickColour_trunk ![c 0 + b 0, c 1 + b 1, 2 * c 0, 2 * c 1, 2 * e]
  have hb : ∑ i, loopExponent TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5)
      ![c 0 + b 0, c 1 + b 1, 2 * c 0, 2 * c 1, 2 * e] i = b 0 + b 1 := by
    simp [loopExponent, Fin.sum_univ_two, hs]
  have hpow := Fintype.sum_pow_mul_eq_add_pow (Σ i, Fin (loopExponent TrunkGraph.graph
    (![0, 1] : Fin 2 → Fin 5) ![c 0 + b 0, c 1 + b 1, 2 * c 0, 2 * c 1, 2 * e] i)) x 2
  simp only [← Finset.card_compl] at hpow
  rw [Fintype.card_sigma] at hpow
  simp only [Fintype.card_fin, hb] at hpow
  rw [graphLikeSum, sum_eq_of_parallel _ fun D s hD => if_neg hD]
  simp only [if_pos, hb, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [show ∑ s : Finset (Σ i, Fin (loopExponent TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5)
    ![c 0 + b 0, c 1 + b 1, 2 * c 0, 2 * c 1, 2 * e] i)), (2 : ℂ) ^ sᶜ.card * x ^ s.card =
      (2 + x) ^ (b 0 + b 1) by simpa only [mul_comm, add_comm] using hpow]
  rw [relLollipopFactor, LollipopTreeSanity.trunkHalf_values.2.1, hs, ← mul_assoc, ← pow_add]
  simp [Fin.sum_univ_two, add_comm]

/-- **The idempotents** for an arc coloured two: the sum has the parallel strands with coefficient
one and the turnbacks with coefficient `-δ⁻¹`, where `δ` is the value of a circle. -/
theorem graphLikeSum_arc (A : ℂˣ) (x y : ℂ) :
    graphLikeSum BallArc.graph (Fin.elim0 : Fin 0 → Fin 1) A (fun _ => 2)
      (fun D _ => open Classical in
        if D = fun _ => TemperleyLiebB.Diagram.id _ then x else y) =
      x - (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ * y := by
  classical
  have hσ : halfStickColouring BallArc.graph (Fin.elim0 : Fin 0 → Fin 1) (fun _ => 2) =
      fun _ => 2 := funext fun e => dif_neg fun ⟨i, _⟩ => i.elim0
  have hu : (Finset.univ : Finset (TemperleyLiebB.Diagram 2 2)) =
      {TemperleyLiebB.Diagram.id 2, TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1)} := by
    decide
  unfold graphLikeSum
  rw [hσ, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (TemperleyLiebB.Diagram 2 2)).symm, hu,
    Finset.sum_pair (by decide)]
  have h1 : (Equiv.funUnique (Fin 1) (TemperleyLiebB.Diagram 2 2)).symm (.id 2) = fun _ => .id 2 :=
    rfl
  have h2 : (Equiv.funUnique (Fin 1) (TemperleyLiebB.Diagram 2 2)).symm
      (.cupCap 0 (Nat.lt_succ_self 1)) ≠ fun _ => .id 2 := fun h => by
    have := congrFun h 0
    revert this
    decide
  have h3 : TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) ≠ .id 2 := by decide
  simp only [if_pos h1, if_neg h2]
  simp [relLollipopFactor, TemperleyLiebB.repr_jonesWenzl_two, h3,
    Finset.card_eq_zero.2 (Subsingleton.elim (_ᶜ) ∅), sub_eq_add_neg]

end LollipopVectors

section GraphLikeVector

open scoped ContDiff
open BordismB Ball FlatLinks

/-- In genus zero without points the one graph-like vector is that of the ball, at every level, and
the raised ball has none: its graph lies halfway up. -/
theorem isGraphLikeVector_dot_iff (B : CGP.UnitBall.Model) (p : ℕ) (A : ℂˣ) (point : Fin 1 → ℕ)
    (σ : Fin 0 → ℕ) (a : ℝ)
    (v : PointStateSpace p A (BandedPoints.empty SpherePoints.sphereSurface)) :
    IsGraphLikeVector (dot 0) (Fin.elim0 : Fin 0 → Fin 0) (Manifold.Orientation.euclidean 2) point
      (ball B) (fun w => ((present B 1 w).1, (present B 1 w).2 + a)) σ v ↔
        a = 0 ∧ v = emptyVector p A (ball B) := by
  have hv : ∀ v, ((dot 0).halfEdges v).card = 0 := fun v =>
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun h => h.1.elim0)
  rw [isGraphLikeVector_iff, isPlanarHandlebody_raise_iff,
    RingVectors.isFlatGraphVector_iff_of_isEmpty (fun e => e.elim0) (by simp [relLollipopFactor])
      (fun i => i.elim0)]
  exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨Or.inr ⟨rfl, nonempty_homeomorph_plane,
    isDeformationRetract_dot 0, Or.inl zero_le_one⟩, h.1, ⟨fun i => i.elim0, fun v h1 => by
      simp [hv] at h1, fun v h3 => by simp [hv] at h3⟩, h.2⟩⟩

/-- At `A⁴ = -1` the constant `η` is not zero. -/
theorem eta_two_ne_zero {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1) : eta 2 A ≠ 0 := by
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -(A : ℂ) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  rw [eta, hinv, sub_neg_eq_add, ← two_mul]
  exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 A.ne_zero)) (mul_ne_zero
    Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))

/-- **Values for the solid torus.**  At `p = 2` and `A⁴ = -1`, where links that are not empty have
no vector, the combination that gives the graph-like vector of the loop coloured `a` is
`(2 (1 - A²)⁻¹) ^ a` times the vector of the solid torus, which is not zero. -/
theorem isFlatGraphVector_ring_two :
    ∃ (o : Manifold.Orientation (𝓡 2) Skein.RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → Skein.RingGraph.region × ℝ),
      (∀ point, IsPlanarHandlebody Skein.StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ) ∧
      ∀ A : ℂˣ, (A : ℂ) ^ 4 = -1 → emptyVector 2 A H ≠ 0 ∧
        ∀ (a : ℕ) (v : PointStateSpace 2 A (BandedPoints.empty flatTorusExtended)),
          IsFlatGraphVector Skein.StripGraphExamples.ring id H κ (fun _ => a) v ↔
            v = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
  obtain ⟨o, H, κ, N, j₁, j₂, hκ, -, hG, hloc, hint⟩ := SolidTorus.exists_isPlanarHandlebody_ring
  have hT := (PointStateSpace.isTangle_empty_inCollar_iff (S := flatTorusExtended) N _).2 ⟨∅, rfl⟩
  exact ⟨o, H, κ, hκ, fun A hA => ⟨PointStateSpace.mk_ne_zero_of_isGluedValue _
    (E' := ⟨ExtendedSurface.empty, inferInstance⟩) hT
    ⟨_, ∅, j₁, j₂, hG, by simp [FramedLink.coe_empty],
      FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty 2 A 0⟩
    (by simpa using eta_two_ne_zero hA), fun a v => by
      have h : IsFlatGraphVector Skein.StripGraphExamples.ring id H
          (fun x => ((κ x).1, (κ x).2 + 0)) (fun _ => a) v ↔
            v = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
        first
        | exact FlatRings.isFlatGraphVector_two (u := 0) le_rfl (hκ 0).injective hloc hint hA a v
        | (have h0 : ∀ e, halfStickColouring StripGraphExamples.ring id (fun _ => a) e = 0 := by
             intro e
             first
             | simp [FlatRings.halfStickColouring_ring]
             | simp [halfStickColouring_ring]
             | simp [RingVectors.halfStickColouring_ring]
             | simp [SolidTorus.halfStickColouring_ring]
             | simp [Skein.StripGraphExamples.halfStickColouring_ring]
             | simp [halfStickColouring, stickColour]
             | simp [halfStickColouring, stickColour, StripGraphExamples.ring]
           -- there is one diagram without points, and its coefficient is one
           have hn : ∀ n : ℕ, n = 0 → ∃ D₀ : TemperleyLiebB.Diagram n n, (∀ D, D = D₀) ∧
               ∀ δ : ℂ, (TemperleyLiebB.TL.basis ℂ δ n).repr
                 (TemperleyLiebB.jonesWenzl ℂ δ n) D₀ = 1 := by
             rintro _ rfl
             have hs : Subsingleton (TemperleyLiebB.Diagram 0 0) := by
               first
               | infer_instance
               | exact ⟨by decide⟩
               | exact ⟨fun D D' => Subtype.ext (Subsingleton.elim _ _)⟩
               | exact ⟨fun D D' => by ext x; exact x.elim0⟩
               | exact ⟨fun D D' => by ext x; exact isEmptyElim x⟩
               | exact ⟨by
                   rintro ⟨f, _⟩ ⟨f', _⟩
                   obtain rfl : f = f' := Subsingleton.elim _ _
                   rfl⟩
             have h1 : ∀ δ : ℂ, TemperleyLiebB.jonesWenzl ℂ δ 0 = 1 := fun δ => by
               first
               | exact TemperleyLiebB.jonesWenzl_zero ..
               | rfl
               | simp [TemperleyLiebB.jonesWenzl]
             have h2 : ∃ D₀ : TemperleyLiebB.Diagram 0 0,
                 ∀ δ : ℂ, TemperleyLiebB.TL.basis ℂ δ 0 D₀ = 1 := by
               first
               | exact ⟨_, fun δ => rfl⟩
               | exact ⟨_, fun δ => TemperleyLiebB.TL.basis_id ..⟩
               | exact ⟨_, fun δ => TemperleyLiebB.TL.basis_one ..⟩
               | exact ⟨_, fun δ => (TemperleyLiebB.TL.one_def ..).symm⟩
               | exact ⟨_, fun δ => (TemperleyLiebB.TL.one_eq_basis ..).symm⟩
               | exact ⟨_, fun δ => (TemperleyLiebB.TL.basis ℂ δ 0).repr.injective
                   ((Module.Basis.repr_self _ _).trans rfl)⟩
               | exact ⟨TemperleyLiebB.Diagram.id 0, fun δ => by
                   simp [TemperleyLiebB.TL.basis, TemperleyLiebB.TL.one_def]⟩
               | exact ⟨TemperleyLiebB.Diagram.id 0, fun δ => rfl⟩
             obtain ⟨D₀, h2⟩ := h2
             refine ⟨D₀, fun D => Subsingleton.elim _ _, fun δ => ?_⟩
             rw [h1, ← h2 δ, Module.Basis.repr_self, Finsupp.single_eq_same]
           choose D₀ hD₀ hc using fun e => hn _ (h0 e)
           have hD : ∀ D, D = D₀ := fun D => funext fun e => hD₀ e (D e)
           have k := FlatRings.isGraphLikeVector_two (u := 0) le_rfl (hκ 0).injective hloc hint hA a
             D₀ v
           try unfold IsFlatGraphVector
           try unfold graphLikeSum
           refine Iff.trans ?_ k
           constructor
           · rintro ⟨w, hw, h⟩
             refine ⟨w D₀, hw D₀, h.trans ?_⟩
             rw [Fintype.sum_eq_single D₀ fun D h' => absurd (hD D) h']
             simp only [hc, Finset.prod_const_one, mul_one]
           · rintro ⟨w, hw, h⟩
             refine ⟨fun _ => w, fun D s => by rw [hD D]; exact hw s, h.trans ?_⟩
             rw [Fintype.sum_eq_single D₀ fun D h' => absurd (hD D) h']
             simp only [hc, Finset.prod_const_one, mul_one])
      simp only [add_zero] at h
      exact h⟩⟩

/-- **Values for the solid torus at odd levels.**  The graph-like vectors of the loop coloured zero
and one are independent.  They are the vector `v₀` of the solid torus and `(1 - A²)⁻¹ (2 v₀ + z)`,
where `z` is that of the solid torus with a circle, an unknot with framing zero in the 3-sphere. -/
theorem exists_isGraphLikeVector_ring {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty) (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar T)
      (v : Fin 2 → PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
      let F : PointFilling (BandedPoints.empty flatTorusExtended) :=
        ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩
      F.IsGluedValue p A N ∅ (eta p A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
      (∀ a : Fin 2,
        IsGraphLikeVector StripGraphExamples.ring id o 0 H κ (fun _ => (a : ℕ)) (v a)) ∧
      v 0 = emptyVector p A H ∧
      v 1 = (1 - (A : ℂ) ^ 2)⁻¹ • ((2 : ℂ) • v 0 + PointStateSpace.mk p A F) ∧
      LinearIndependent ℂ v := by
  obtain ⟨o, H, κ, N, T, hT, hκ, hN, h1, hi⟩ := RingVectors.exists_isFlatGraphVector p A
  have hsmall : ∀ a : Fin 2, (fun _ => (a : ℕ)) ∈
      lollipopColourings StripGraphExamples.ring (id : Fin 1 → Fin 1) p := fun a => by
    rw [LollipopTreeSanity.lollipopColourings_ring]
    show (a : ℕ) + 1 ≤ (p - 1) / 2
    omega
  have hG := LollipopTreeSanity.isLollipopTree_ring
  refine ⟨o, H, κ, N, T, hT, ![emptyVector p A H, _], hN, Fin.forall_fin_two.2
    ⟨⟨Or.inl hG, hκ 0, hsmall 0, ?_⟩, ⟨Or.inl hG, hκ 0, hsmall 1, h1⟩⟩, rfl, rfl, ?_⟩
  · exact (RingVectors.isFlatGraphVector_iff_of_isEmpty (halfStickColouring_ring _)
      (relLollipopFactor_ring _ _) (fun i => by simp [loopExponent, stickColour_ring]) _).2 rfl
  have hne : ∀ k, 0 < k → k < 2 * p → (A : ℂ) ^ k ≠ 1 := fun k h h' =>
    hA.pow_ne_one_of_pos_of_lt h.ne' h'
  have h8 := hne 8 (by norm_num) (by omega)
  have h6 := hne 6 (by norm_num) (by omega)
  have h2 := hne 2 (by norm_num) (by omega)
  have hinv := A.mul_inv
  have hi' := LinearIndependent.pair_iff.1 (hi
    (eta_ne_zero_and_kappa_ne_zero hp (by omega) A (Or.inl hA)).1
    (fun h => h8 (by
      linear_combination ((A : ℂ) ^ 4 - 1) * (-(A : ℂ) ^ 2 * h -
        ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hinv)))
    fun h => mul_ne_zero (sub_ne_zero.2 h6) (sub_ne_zero.2 h2) (by
      linear_combination -(A : ℂ) ^ 4 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) *
        ((A : ℂ) ^ 2 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 - 1) * hinv))
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain ⟨hs, ht⟩ := hi' (s + t * ((1 - (A : ℂ) ^ 2)⁻¹ * 2)) (t * (1 - (A : ℂ) ^ 2)⁻¹)
    (Eq.trans (by module) hst)
  obtain rfl := (mul_eq_zero.1 ht).resolve_right (inv_ne_zero (sub_ne_zero.2 h2.symm))
  exact ⟨by simpa using hs, rfl⟩

/-- **The small colours.**  The loop coloured `a` has a graph-like vector exactly when `a` is small,
and none when the loop is counted twice, since then the graph is no lollipop tree. -/
theorem exists_isGraphLikeVector_ring_iff :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ), ∀ (p : ℕ) (A : ℂˣ),
      (∀ a, (∃ v : PointStateSpace p A (BandedPoints.empty flatTorusExtended),
        IsGraphLikeVector StripGraphExamples.ring id o 0 H κ (fun _ => a) v) ↔ 2 * a + 3 ≤ p) ∧
      ∀ σ (v : PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
        ¬ IsGraphLikeVector StripGraphExamples.ring (![0, 0] : Fin 2 → Fin 1) o 0 H κ σ v := by
  obtain ⟨o, H, κ, -, -, -, hκ, -⟩ := SolidTorus.exists_isPlanarHandlebody_ring
  have hmem : ∀ p a, (fun _ => a) ∈
      lollipopColourings StripGraphExamples.ring (id : Fin 1 → Fin 1) p ↔ 2 * a + 3 ≤ p :=
    fun p a => by
      rw [LollipopTreeSanity.lollipopColourings_ring]
      show a + 1 ≤ (p - 1) / 2 ↔ _
      omega
  refine ⟨o, H, κ, fun p A => ⟨fun a => ⟨fun ⟨v, hv⟩ => (hmem p a).1 hv.small, fun ha => ?_⟩,
    fun σ v hv => ?_⟩⟩
  · obtain ⟨v, hv, -⟩ := exists_isGraphLikeVector_of_isLollipopTree (A := A)
      LollipopTreeSanity.isLollipopTree_ring (hκ 0) ((hmem p a).2 ha)
    exact ⟨v, hv⟩
  · rcases hv.tree with h | h
    · exact absurd (h.2.2.1 (show (![0, 0] : Fin 2 → Fin 1) 0 = ![0, 0] 1 from rfl)) (by decide)
    · exact two_ne_zero h.1

/-- **The circles lie above the graph.**  The loop coloured zero with one circle keeps a flat vector
when the solid torus is raised, and has none when it is lowered under level zero. -/
theorem exists_isFlatVector_raised (p : ℕ) (A : ℂˣ) :
    ∃ (o : Manifold.Orientation (𝓡 2) RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → RingGraph.region × ℝ),
      (∀ point, IsPlanarHandlebody StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ) ∧
      (∀ u ≥ 0, ∃ v : PointStateSpace p A (BandedPoints.empty flatTorusExtended),
        IsFlatVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u)) (fun _ => 0)
          (fun _ => TemperleyLiebB.Diagram.id 0) {(⟨0, 0⟩ : Σ _ : Fin 1, Fin 1)} v) ∧
      ∃ u, ∀ v : PointStateSpace p A (BandedPoints.empty flatTorusExtended),
        ¬ IsFlatVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u)) (fun _ => 0)
          (fun _ => TemperleyLiebB.Diagram.id 0) {(⟨0, 0⟩ : Σ _ : Fin 1, Fin 1)} v := by
  obtain ⟨o, H, κ, N, j₁, j₂, hκ, -, hG, hloc, hint⟩ := SolidTorus.exists_isPlanarHandlebody_ring
  refine ⟨o, H, κ, hκ, fun u hu => FlatRings.exists_isFlatVector hu (hκ 0).injective hloc hint
    (fun _ => rfl) _ _, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_range
    (continuous_snd.comp (hκ 0).contMDiff.continuous)).bddAbove
  refine ⟨-M, ?_⟩
  rintro v ⟨C, Z, l, T, K, hT, -, hZ, -, -, hκK, -⟩
  obtain ⟨hl, D', hD'⟩ := hZ _ (Finset.mem_singleton_self _)
  obtain ⟨x, hx⟩ := nonempty_of_isTangleState (e := 0) (by simp) hD'
  obtain ⟨y, -, hy⟩ := hκK.symm.subset (Or.inr (mem_iUnion₂.2
    ⟨_, Finset.mem_singleton_self _, show (x, _) ∈ _ from ⟨hx, rfl⟩⟩))
  have h1 := (Prod.mk.inj hy).2
  have h2 := hM ⟨y, rfl⟩
  simp only [Function.comp_apply] at h2
  linarith

/-- At `p = 3` and `A = exp (π i / 3)` every link in one piece of the 3-sphere pairs to `1` with the
other piece. -/
theorem exists_linearMap_eq_one {S : ExtendedSurface} {H : ExtendedBordismB ExtendedSurface.empty S}
    {N : ExtendedBordismB S ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ φ : PointStateSpace 3 A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
      ∀ T hT, φ (.mk 3 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1 := by
  classical
  have hK : (BandedPoints.empty S).IsTangle N.toBordismB.inCollar
      ((∅ : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) : Set N.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N.reverse ∅
  let K : Set N.toBordismB.carrier := (∅ : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
  let z : PointFilling (BandedPoints.empty S) → ℂ := fun G =>
    if ∃ v, G.IsGluedValue 3 A N K v then 1 else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 3 A N K hK z
    (fun G => by
      by_cases h : ∃ v, G.IsGluedValue 3 A N K v
      · obtain ⟨v, hv⟩ := h
        left
        simp only [z, if_pos (⟨v, hv⟩ : ∃ v, G.IsGluedValue 3 A N K v)]
        obtain ⟨X, L, i₁, i₂, -, -, hval⟩ := id hv
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hv
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => absurd hG (BandedPointsSanity.not_hasTurnback_empty G)
  refine ⟨φ, fun T hT => ?_⟩
  obtain ⟨L, hL⟩ := BandedPoints.IsTangle.exists_framedLink_union hG.1 hT hK
  obtain ⟨v, hv⟩ := BandedPointsSanity.exists_isExtendedValue_extendedSphere 3 A 0 L
  exact (hφ _).trans (if_pos ⟨v, _, L, j₁, j₂, hG, hL, hv⟩)

/-- **Values for the solid torus at `p = 3`.**  At `A = exp (π i / 3)` every link in the solid torus
pairs to `1` with the other solid torus of the 3-sphere, and the combination that gives the
graph-like vector of the loop coloured `a` to `(3 (1 - A²)⁻¹) ^ a`: each circle that is kept counts
`1`, each one left out `2`. -/
theorem isFlatGraphVector_ring_three :
    ∃ (o : Manifold.Orientation (𝓡 2) Skein.RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → Skein.RingGraph.region × ℝ),
      (∀ point, IsPlanarHandlebody Skein.StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ) ∧
      ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) →
        ∃ φ : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
          (∀ T hT, φ (.mk 3 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
          ∀ a : ℕ,
            (∃ v : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended),
              IsFlatGraphVector Skein.StripGraphExamples.ring id H κ (fun _ => a) v) ∧
            ∀ v, IsFlatGraphVector Skein.StripGraphExamples.ring id H κ (fun _ => a) v →
              φ v = (3 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a := by
  obtain ⟨o, H, κ, N, j₁, j₂, hκ, -, hG, hloc, hint⟩ := SolidTorus.exists_isPlanarHandlebody_ring
  refine ⟨o, H, κ, hκ, fun A hA => ?_⟩
  obtain ⟨φ, hone⟩ := exists_linearMap_eq_one hG A hA
  refine ⟨φ, hone, fun a => ⟨?_, ?_⟩⟩
  · choose w hw using FlatRings.exists_isFlatVector (p := 3) (A := A) le_rfl (hκ 0).injective hloc
      hint (halfStickColouring_ring (R := StripGraphExamples.ring) fun _ => a)
      (n := loopExponent StripGraphExamples.ring id fun _ => a)
    exact ⟨_, w, by simpa using hw, rfl⟩
  · rintro v ⟨w, hw, rfl⟩
    have h0 := halfStickColouring_ring (R := StripGraphExamples.ring) fun _ => a
    have hsub := fun e => FurtherTheory.subsingleton_diagram ((h0 e).trans_le zero_le_one)
    have hw1 : ∀ D s, φ (w D s) = 1 := fun D s => by
      obtain ⟨C, Z, l, T, K, hT, -, -, -, -, -, -, hmk⟩ := hw D s
      rw [← hmk]
      exact hone T hT
    rw [graphLikeSum, relLollipopFactor_ring, one_smul, map_sum,
      Fintype.sum_subsingleton _ fun e => TemperleyLiebB.Diagram.id _, map_sum]
    simp only [map_smul, hw1, smul_eq_mul, mul_one]
    rw [Finset.prod_eq_one fun e _ =>
      FurtherTheory.repr_jonesWenzl_le_one _ ((h0 e).trans_le zero_le_one) _]
    simp only [mul_one]
    rw [← Finset.mul_sum, sum_loopExponent_ring]
    have h2 := Fintype.sum_pow_mul_eq_add_pow
      (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)) (1 : ℂ) 2
    simp only [one_pow, one_mul, ← Finset.card_compl] at h2
    rw [h2, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_loopExponent_ring]
    ring

end GraphLikeVector

section Arc

open scoped ContDiff
open BordismB AlgebraicTopology

/-- The ball is a product over a disc with an arc at level zero, whose two ends are points of the
colour `c`, exactly when the two vertices have this colour. -/
theorem isPlanarHandlebody_arc_iff (B : CGP.UnitBall.Model) (c : ℕ) (point : Fin 2 → ℕ) :
    IsPlanarHandlebody BallArc.graph (Manifold.Orientation.euclidean 2) point (BallArc.points c)
      (Ball.ball B) (BallArc.presentation B) ↔ ∀ v, point v = c := by
  constructor
  · intro h v
    obtain ⟨φ, hφ⟩ := exists_equiv_pointEnds h
    have h1 := hφ (φ.symm ⟨v, BallArc.card_halfEdges v⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  · intro h
    obtain rfl : point = fun _ => c := funext h
    exact BallArc.isPlanarHandlebody B c

/-- Two points of the sphere that run opposite ways along the rim of the disc are never the points
of such a product: no flat band joins them. -/
theorem not_isPlanarHandlebody_opposed (B : CGP.UnitBall.Model) {nV nE : ℕ}
    (G : Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) nV nE)
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (point : Fin nV → ℕ)
    (c : Fin 2 → ℕ) :
    ¬ IsPlanarHandlebody G o point (SpherePoints.points c) (Ball.ball B)
      (BallArc.presentation B) :=
  BallArc.not_isPlanarHandlebody B G o point c

/-- The ball with an arc coloured one has a graph-like vector, a flat band over the arc, and it is
not zero at `p = 3`. -/
theorem exists_isGraphLikeVector_arc :
    ∃ B : CGP.UnitBall.Model, ∀ (p : ℕ) (A : ℂˣ),
      ∃ v : PointStateSpace p A (BallArc.points 1),
        IsGraphLikeVector BallArc.graph (Fin.elim0 : Fin 0 → Fin 1)
          (Manifold.Orientation.euclidean 2) (fun _ => 1) (Ball.ball B) (BallArc.presentation B)
          (fun _ => 1) v ∧
        (p = 3 → (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3) → v ≠ 0) := by
  classical
  obtain ⟨B, -, j₁, j₂, -, -, -, -, hglue, -⟩ := CGP.UnitBall.exists_model_halves
  obtain ⟨g, hg⟩ := FurtherTheory.exists_isAbsProfile
  refine ⟨B, fun p A => ⟨_, BallArc.isGraphLikeVector B p A hg, ?_⟩⟩
  rintro rfl hA h0
  let F := BallArc.filling B hg
  have hsub : Subsingleton
      (singularCohomologyB ℝ SpherePoints.sphereSurface.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let N : ExtendedBordismB SpherePoints.sphereSurface ExtendedSurface.empty := ⟨B.W.reverse, 0⟩
  have hG : F.2.1.IsGluing N (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) j₁ j₂ := by
    obtain ⟨β, hβ, -⟩ := SpherePoints.sphereSurface.isLagrangian
    refine ⟨hglue, β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
      (fun a _ b _ => by rw [Subsingleton.elim a 0]; simp)
      (fun x _ _ _ _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)]
    rfl
  have hT := BallArc.isTangle_band B hg
  obtain ⟨L, hL⟩ := BandedPoints.IsTangle.exists_framedLink_union (W₂ := N.toBordismB) hG.1 hT hT
  obtain ⟨v, hv⟩ := BandedPointsSanity.exists_isExtendedValue_extendedSphere 3 A 0 L
  let z : PointFilling (BallArc.points 1) → ℂ := fun G =>
    if ∃ w, G.IsGluedValue 3 A N F.2.2.1 w then 1 else 0
  obtain ⟨ψ, hψ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 3 A N F.2.2.1 hT z
    (fun G => by
      by_cases h : ∃ w, G.IsGluedValue 3 A N F.2.2.1 w
      · obtain ⟨w, hw⟩ := h
        left
        simp only [z, if_pos (⟨w, hw⟩ : ∃ w, G.IsGluedValue 3 A N F.2.2.1 w)]
        obtain ⟨X, L, i₁, i₂, -, -, hval⟩ := id hw
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hw
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => absurd (BandedPointsSanity.exists_two_le_colour hG).choose_spec (by
      show ¬ 2 ≤ 1
      norm_num)
  have h' := hψ F
  rw [h0, map_zero] at h'
  exact one_ne_zero (α := ℂ) (h'.trans (if_pos ⟨v, _, L, j₁, j₂, hG, hL, hv⟩)).symm

end Arc

section SkeinModule

open scoped ContDiff
open BordismB WRT.PointStateSpace

/-- **One vector for each colouring.**  Where `θ_p` has one value on every closed manifold, the
graph-like vector does not depend on the states, levels and tangles that it is built of, with
coloured points too. -/
theorem isGraphLikeVector_unique {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {o : Manifold.Orientation (𝓡 2) F}
    {point : Fin nV → ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ}
    (hu : HasUniqueValues p A) {σ : Fin nE → ℕ} {v v' : PointStateSpace p A P}
    (h : IsGraphLikeVector G loop o point H κ σ v)
    (h' : IsGraphLikeVector G loop o point H κ σ v') : v = v' := by
  rcases h.tree with hG | ⟨rfl, ⟨e⟩, -⟩
  · exact IsFlatGraphVector.unique hu (Or.inl hG) h.handlebody.isFlatPresentation h.small h.eq_sum
      h'.eq_sum
  · obtain ⟨w, hw, rfl⟩ := h.eq_sum
    obtain ⟨w', hw', rfl⟩ := h'.eq_sum
    have hpoint : ∀ a ∈ G.pointEnds, halfStickColouring G loop σ a.1 = point (G.ends a.1 a.2) :=
      fun a ha => (halfStickColouring_of_ne fun i => i.elim0).trans <|
        h.small.2.1 _ (Finset.mem_filter.1 ha).2 a (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    rw [show w = w' from funext fun D => funext fun s => (hw D s).unique hu
      h.handlebody.isFlatPresentation e (fun i => i.elim0) hpoint (hw' D s)]

/-- At `p = 3` and `A = exp (π i / 3)` each small colouring has at most one graph-like vector, with
no hypothesis on values. -/
theorem isGraphLikeVector_unique_three {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {o : Manifold.Orientation (𝓡 2) F}
    {point : Fin nV → ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) {σ : Fin nE → ℕ}
    {v v' : PointStateSpace 3 A P} (h : IsGraphLikeVector G loop o point H κ σ v)
    (h' : IsGraphLikeVector G loop o point H κ σ v') : v = v' :=
  isGraphLikeVector_unique (BandedPointsSanity.hasUniqueValues_three A hA) h h'

/-- **Link with the skein module.**  Without coloured points the inside of the handlebody is the
thickened surface, and the combination that gives the graph-like vector is the vector of the
graph-like element. -/
theorem exists_eq_of_isFlatGraphVector {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {o : Manifold.Orientation (𝓡 2) F}
    {point : Fin nV → ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
    (hκ : IsPlanarHandlebody G o point (BandedPoints.empty S) H κ) :
    ∃ ι : F × ℝ → H.toBordismB.carrier,
      (IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Function.Injective ι ∧
        (thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
        range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) ∧
      ∀ (p : ℕ) (A : ℂˣ) (Φ : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)), IsSkeinVectorMap H Φ → ∀ σ x v,
          IsGraphLikeElement G loop o A σ x → IsFlatGraphVector G loop H κ σ v →
            v = Φ (SkeinModule.map (thickenedOrientation o) H.toBordismB.orientation ℂ A ι x) := by
  obtain ⟨φ, -⟩ := exists_equiv_pointEnds hκ
  obtain ⟨ρ, hρ, hr, hc, hd⟩ := hκ.range_eq
  obtain ⟨ι, Θ, hι, hΘ, hΘ0, hΘb, hΘi, hκι⟩ :=
    exists_innerMap hκ.contMDiff hκ.injective hκ.preserves hρ hr hc hd
  refine ⟨ι, hι, fun p A Φ hΦ σ x v hx h => ?_⟩
  obtain ⟨w, hw, -⟩ := id h
  exact (isFlatGraphVector_iff_eq_skeinVector (Φ := Φ.comp (SkeinModule.map ..))
    (fun v hv => (φ.symm ⟨v, hv⟩).elim0) hκ.contMDiff hκ.injective
    (fun y => (hκ.preserves y).bijective_mfderiv.injective)
    (fun T hT n b hb hTb L hL => mk_eq_skeinVector hΦ hι hΘ hΘ0 hΘb hΘi hκι hT hb hTb hL)
    (fun D s => ⟨_, hw D s⟩) hx v).1 h

/-- So without coloured points graph-like vectors are the vectors of graph-like elements. -/
theorem exists_eq_of_isGraphLikeVector {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}
    {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {o : Manifold.Orientation (𝓡 2) F}
    {point : Fin nV → ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
    (hκ : IsPlanarHandlebody G o point (BandedPoints.empty S) H κ) :
    ∃ ι : F × ℝ → H.toBordismB.carrier,
      (thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      ∀ (p : ℕ) (A : ℂˣ) (Φ : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)), IsSkeinVectorMap H Φ → ∀ σ x v,
          IsGraphLikeElement G loop o A σ x → IsGraphLikeVector G loop o point H κ σ v →
            v = Φ (SkeinModule.map (thickenedOrientation o) H.toBordismB.orientation ℂ A ι x) := by
  obtain ⟨ι, hι, h⟩ := exists_eq_of_isFlatGraphVector (loop := loop) hκ
  exact ⟨ι, hι.2.2.1, fun p A Φ hΦ σ x v hx hv => h p A Φ hΦ σ x v hx hv.eq_sum⟩

end SkeinModule

end FurtherTheorems.GraphLikeBasis.Sanity
