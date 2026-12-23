/-
Tests for knotted trivalent graphs in the 3-sphere.
-/
import Canon.Knot.TrivalentGraph
import Canon.Knot.TrivalentGraph.Witnesses.Examples
import Canon.Lemmas.Knot.TrivalentGraph.CubedAnnulus

/-!
# Tests for `Knot.KnottedTrivalentGraph`

* The graph: twice the number of edges is three times the number of vertices, so the number of
  vertices is even and no graph has one vertex; exactly three ends of bands lie on each disc.
* The ribbon: the discs and the bands are embedded closed discs and bands; discs are disjoint,
  bands are disjoint; a band meets a disc only at its end, in a boundary point of the disc of
  its end vertex.
* The closed bands: they are compact, disjoint from the discs, from the bands and from each
  other; twice around is the identity of the parametrisation; the sign is determined by the band; the boundary of a band is connected when the band closes up
  with a half turn (half-integer framing) and is not connected when it closes up without one.
* Examples: the theta graph in space with its prism ribbon, the flat annulus, a Möbius band.
* Tameness: the ribbon is locally planar, so it has empty interior and is a proper part of the
  3-sphere, and a part of the sphere with interior is the ribbon of no graph.  Each piece moves
  near each of its points in proportion to its parameters; a round annulus parametrised by the
  cube of its side is no closed band, while smooth immersions and maps with corners qualify.  The
  three examples also have a collar, `Knot.KnottedTrivalentGraph.HasCollar`, and in a graph with a collar every
  disc is the middle slice of an embedded solid cylinder.
* The library's ribbon graphs in any space, `RibbonTrivalentGraph`, give knotted trivalent
  graphs with a collar when the space is mapped into the 3-sphere so that the image of the ribbon
  is locally planar and its pieces are piecewise smoothly immersed, with the same ribbon.
-/

namespace Knot.KnottedTrivalentGraph

open Set Metric Topology Asymptotics Filter Real
open scoped ContDiff

/-! ### The graph -/

/-- Property.  The ends of the edges counted in two ways, two for every edge and three for
every vertex: twice the number of edges is three times the number of vertices. -/
theorem two_mul_nE (Γ : KnottedTrivalentGraph) : 2 * Γ.nE = 3 * Γ.nV :=
  KTG.two_mul_nE Γ

/-- Property.  A knotted trivalent graph has an even number of vertices. -/
theorem even_nV (Γ : KnottedTrivalentGraph) : Even Γ.nV := by
  have h := KTG.two_mul_nE Γ
  exact ⟨Γ.nE - Γ.nV, by omega⟩

/-- Non-example.  No knotted trivalent graph has exactly one vertex: a single vertex with loops
has an even valence. -/
theorem nV_ne_one (Γ : KnottedTrivalentGraph) : Γ.nV ≠ 1 := by
  have h := KTG.two_mul_nE Γ
  omega

/-- Property.  Exactly three ends of bands lie on the disc of a vertex: the vertex is
trivalent in the ribbon. -/
theorem card_band_end_mem_range_disc (Γ : KnottedTrivalentGraph) (v : Fin Γ.nV) :
    Nat.card {q : Fin Γ.nE × Bool //
      Γ.band q.1 (if q.2 then 1 else 0, ⟨0, by norm_num⟩) ∈ range (Γ.disc v)} = 3 :=
  KTG.card_band_end_mem_range_disc Γ v

/-! ### The ribbon -/

/-- Property.  The disc of a vertex is embedded: its map is a closed embedding. -/
theorem isClosedEmbedding_disc (Γ : KnottedTrivalentGraph) (v : Fin Γ.nV) :
    IsClosedEmbedding (Γ.disc v) :=
  KTG.isClosedEmbedding_disc Γ v

/-- Property.  The band of an edge is embedded: its map is a closed embedding. -/
theorem isClosedEmbedding_band (Γ : KnottedTrivalentGraph) (i : Fin Γ.nE) :
    IsClosedEmbedding (Γ.band i) :=
  KTG.isClosedEmbedding_band Γ i

/-- Property.  The discs of two vertices are disjoint. -/
theorem disjoint_range_disc (Γ : KnottedTrivalentGraph) {v w : Fin Γ.nV} (h : v ≠ w) :
    Disjoint (range (Γ.disc v)) (range (Γ.disc w)) :=
  KTG.disjoint_range_disc Γ h

/-- Property.  The bands of two edges are disjoint. -/
theorem disjoint_range_band (Γ : KnottedTrivalentGraph) {i k : Fin Γ.nE} (h : i ≠ k) :
    Disjoint (range (Γ.band i)) (range (Γ.band k)) :=
  KTG.disjoint_range_band Γ h

/-- Property.  A band meets a disc only in a boundary point of the disc and at one of the two
ends of the band, and then the disc is the disc of the vertex at that end of the edge. -/
theorem norm_eq_one_of_disc_eq_band (Γ : KnottedTrivalentGraph) {v : Fin Γ.nV}
    {p : closedBall (0 : ℝ × ℝ) 1} {i : Fin Γ.nE} {q : unitInterval × Icc (-1 : ℝ) 1}
    (h : Γ.disc v p = Γ.band i q) :
    ‖(p : ℝ × ℝ)‖ = 1 ∧ ∃ b : Bool, q.1 = (if b then 1 else 0) ∧ v = Γ.ends (i, b) :=
  KTG.norm_eq_one_of_disc_eq_band Γ h

/-! ### The closed bands -/

/-- Property.  A closed band is a compact subset of the sphere, although it is parametrised by
the whole strip. -/
theorem isCompact_range_ring (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC) :
    IsCompact (range (Γ.ring j)) :=
  KTG.isCompact_range_ring Γ j

/-- Property.  A closed band is disjoint from the disc of every vertex. -/
theorem disjoint_range_disc_range_ring (Γ : KnottedTrivalentGraph) (v : Fin Γ.nV)
    (j : Fin Γ.nC) : Disjoint (range (Γ.disc v)) (range (Γ.ring j)) :=
  KTG.disjoint_range_disc_range_ring Γ v j

/-- Property.  A closed band is disjoint from the band of every edge. -/
theorem disjoint_range_band_range_ring (Γ : KnottedTrivalentGraph) (i : Fin Γ.nE)
    (j : Fin Γ.nC) : Disjoint (range (Γ.band i)) (range (Γ.ring j)) :=
  KTG.disjoint_range_band_range_ring Γ i j

/-- Property.  The closed bands of two closed components are disjoint, all their turns
included. -/
theorem disjoint_range_ring (Γ : KnottedTrivalentGraph) {j k : Fin Γ.nC} (h : j ≠ k) :
    Disjoint (range (Γ.ring j)) (range (Γ.ring k)) :=
  KTG.disjoint_range_ring Γ h

/-- Property.  Two turns of the strip give every point of a closed band again, whether the band
closes up with a half turn or not. -/
theorem ring_add_two (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC) (t : ℝ) (s : Icc (-1 : ℝ) 1) :
    Γ.ring j (t + 2, s) = Γ.ring j (t, s) :=
  KTG.ring_add_two Γ j t s

/-- Property.  The sign of a closed band is determined by the band: it is `1` exactly when the
strip repeats after one turn without the flip of the interval. -/
theorem twist_eq_one_iff (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC) :
    Γ.twist j = 1 ↔ ∀ t s, Γ.ring j (t + 1, s) = Γ.ring j (t, s) :=
  KTG.twist_eq_one_iff Γ j

/-- Property.  A closed band with the sign `-1` is a Möbius band: its boundary, the image of the
two lines `s = 1` and `s = -1`, is connected.  This is a half-integer framing. -/
theorem isConnected_ring_boundary (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC)
    (h : Γ.twist j = -1) : IsConnected (Γ.ring j '' {q | |(q.2 : ℝ)| = 1}) :=
  KTG.isConnected_ring_boundary_of_twist_eq_neg_one Γ j h

/-- Property.  A closed band with the sign `1` is an annulus: its boundary is not connected.
This is an integer framing. -/
theorem not_isPreconnected_ring_boundary (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC)
    (h : Γ.twist j = 1) : ¬ IsPreconnected (Γ.ring j '' {q | |(q.2 : ℝ)| = 1}) :=
  KTG.not_isPreconnected_ring_boundary_of_twist_eq_one Γ j h

/-! ### Examples -/

/-- Example.  The theta graph in space with its prism ribbon, seen in the 3-sphere through the
inverse stereographic projection: two vertices and three edges, each edge from the vertex `0`
to the vertex `1`; the discs are the squares `[-1, 1]²` at the heights `0` and `4`, and the
bands are vertical, over the boundary of the square, the point `(t, s)` at the height `4 t`. -/
theorem exists_theta :
    ∃ Γ : KnottedTrivalentGraph, Γ.nV = 2 ∧ Γ.nE = 3 ∧ Γ.nC = 0 ∧
      (∀ i b, (Γ.ends (i, b) : ℕ) = if b then 1 else 0) ∧
      (∀ v p, Γ.disc v p = stereoInv !₂[(p : ℝ × ℝ).1, (p : ℝ × ℝ).2, 4 * ((v : ℕ) : ℝ)]) ∧
      ∀ i q, ∃ x y : ℝ, max |x| |y| = 1 ∧ Γ.band i q = stereoInv !₂[x, y, 4 * (q.1 : ℝ)] :=
  ⟨KTG.prismTheta, rfl, rfl, rfl, KTG.prismTheta_ends, KTG.prismTheta_disc, KTG.prismTheta_band⟩

/-- Example.  The flat unknot: no vertices, one closed band with the sign `1`, which lies on the
great 2-sphere `x₂ = 0`. -/
theorem exists_flat_unknot :
    ∃ Γ : KnottedTrivalentGraph, Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1 ∧ (∀ j, Γ.twist j = 1) ∧
      ∀ j q, (Γ.ring j q : EuclideanSpace ℝ (Fin 4)) 2 = 0 :=
  ⟨KTG.flatUnknot, rfl, rfl, rfl, KTG.flatUnknot_twist, KTG.flatUnknot_ring_apply_two⟩

/-- Example.  A Möbius band: no vertices and one closed band, whose boundary is connected.  The
ribbon of this graph is not orientable. -/
theorem exists_moebius :
    ∃ Γ : KnottedTrivalentGraph, Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1 ∧
      ∀ j, IsConnected (Γ.ring j '' {q | |(q.2 : ℝ)| = 1}) := by
  obtain ⟨Γ, -, hV, hE, hC, ht⟩ := KTG.exists_moebius
  exact ⟨Γ, hV, hE, hC, fun j => KTG.isConnected_ring_boundary_of_twist_eq_neg_one Γ j (ht j)⟩

/-! ### Tameness -/

/-- Property.  The ribbon of a tame embedding contains no ball of the 3-sphere: near each of its
points it lies in a plane of a chart. -/
theorem interior_ribbon_eq_empty (Γ : KnottedTrivalentGraph) :
    interior ((⋃ v, range (Γ.disc v)) ∪ (⋃ i, range (Γ.band i)) ∪ ⋃ j, range (Γ.ring j)) = ∅ :=
  interior_eq_empty_of_isLocallyPlanar Γ.isLocallyPlanar

/-- Property.  Each point of a disc has a chart of the sphere in which the nearby part of the
disc lies in the plane `z = 0`. -/
theorem exists_chart_disc (Γ : KnottedTrivalentGraph) (v : Fin Γ.nV)
    (p : closedBall (0 : ℝ × ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ((ℝ × ℝ) × ℝ),
      Γ.disc v p ∈ φ.source ∧ ∀ q, Γ.disc v q ∈ φ.source → (φ (Γ.disc v q)).2 = 0 := by
  obtain ⟨φ, h, hφ⟩ := Γ.isLocallyPlanar _ (Or.inl (Or.inl (mem_iUnion.2 ⟨v, mem_range_self p⟩)))
  exact ⟨φ, h, fun q hq => hφ _ ⟨hq, Or.inl (Or.inl (mem_iUnion.2 ⟨v, mem_range_self q⟩))⟩⟩

/-- Property.  Near each of its points a disc stretches and shrinks the distances from the point
by bounded factors only: it has neither a cusp nor a crease of infinite slope. -/
theorem isBigO_disc (Γ : KnottedTrivalentGraph) (v : Fin Γ.nV) (p : closedBall (0 : ℝ × ℝ) 1) :
    ((fun q => (Γ.disc v q : EuclideanSpace ℝ (Fin 4)) - Γ.disc v p) =O[𝓝 p]
        fun q => (q : ℝ × ℝ) - p) ∧
      (fun q : closedBall (0 : ℝ × ℝ) 1 => (q : ℝ × ℝ) - p) =O[𝓝 p]
        fun q => (Γ.disc v q : EuclideanSpace ℝ (Fin 4)) - Γ.disc v p := by
  rw [nhds_subtype_eq_comap]
  exact (Γ.isPiecewiseImmersed_disc v).isBigO_both p

/-- Property.  Near each of its points a band stretches and shrinks the distances from the point
by bounded factors only. -/
theorem isBigO_band (Γ : KnottedTrivalentGraph) (i : Fin Γ.nE)
    (p : unitInterval × Icc (-1 : ℝ) 1) :
    ((fun q => (Γ.band i q : EuclideanSpace ℝ (Fin 4)) - Γ.band i p) =O[𝓝 p]
        fun q => ((q.1 : ℝ), (q.2 : ℝ)) - ((p.1 : ℝ), (p.2 : ℝ))) ∧
      (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)) - ((p.1 : ℝ), (p.2 : ℝ)))
        =O[𝓝 p] fun q => (Γ.band i q : EuclideanSpace ℝ (Fin 4)) - Γ.band i p := by
  rw [show 𝓝 p = comap (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
    (𝓝 ((p.1 : ℝ), (p.2 : ℝ))) from (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal).nhds_eq_comap p]
  exact (Γ.isPiecewiseImmersed_band i).isBigO_both p

/-- Property.  Near each of its points a closed band stretches and shrinks the distances from the
point by bounded factors only. -/
theorem isBigO_ring (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC) (p : ℝ × Icc (-1 : ℝ) 1) :
    ((fun q => (Γ.ring j q : EuclideanSpace ℝ (Fin 4)) - Γ.ring j p) =O[𝓝 p]
        fun q => (q.1, (q.2 : ℝ)) - (p.1, (p.2 : ℝ))) ∧
      (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)) - (p.1, (p.2 : ℝ))) =O[𝓝 p]
        fun q => (Γ.ring j q : EuclideanSpace ℝ (Fin 4)) - Γ.ring j p := by
  rw [show 𝓝 p = comap (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ))) (𝓝 (p.1, (p.2 : ℝ)))
    from (IsInducing.id.prodMap IsInducing.subtypeVal).nhds_eq_comap p]
  exact (Γ.isPiecewiseImmersed_ring j).isBigO_both p

/-- Property.  A smooth immersion of the plane is piecewise immersed on every part of it. -/
theorem isPiecewiseImmersed_of_immersion {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (hi : ∀ p, Function.Injective (fderiv ℝ F p)) (S : Set (ℝ × ℝ)) :
    IsPiecewiseImmersed Subtype.val fun p : S => F p :=
  .of_immersion F (fun _ => rfl) (fun _ => hF.contDiffAt) fun _ => hi _

/-- Example.  Corners are allowed: the square annulus, the sweep of the boundary of a square, is
piecewise immersed. -/
theorem isPiecewiseImmersed_square_annulus :
    IsPiecewiseImmersed (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      fun q => SquareLoop.sweep 0 2 1 (q.1, q.2) :=
  KTG.isPiecewiseImmersed_sweep 0 one_pos one_lt_two

/-- Non-example.  A round annulus whose side parameter is cubed is a continuous, periodic and
injective map of the strip with a locally planar image, but no closed band: its parametrisation
is not an immersion along the core. -/
theorem ring_ne_cubed_annulus (Γ : KnottedTrivalentGraph) (j : Fin Γ.nC) :
    ¬ ∀ q : ℝ × Icc (-1 : ℝ) 1, Γ.ring j q = stereoInv
      !₂[(2 + (q.2 : ℝ) ^ 3) * cos (2 * π * q.1), (2 + (q.2 : ℝ) ^ 3) * sin (2 * π * q.1), 0] :=
  fun h => KTG.not_isBigO_cubed _ (by simpa only [h] using (isBigO_ring Γ j (0, ⟨0, by norm_num⟩)).2)

/-- Non-example.  The whole 3-sphere is not the ribbon of a knotted trivalent graph. -/
theorem ribbon_ne_univ (Γ : KnottedTrivalentGraph) :
    ((⋃ v, range (Γ.disc v)) ∪ (⋃ i, range (Γ.band i)) ∪ ⋃ j, range (Γ.ring j)) ≠ univ := by
  intro h
  have h' := interior_ribbon_eq_empty Γ
  rw [h, interior_univ] at h'
  have hpole : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  exact Set.eq_empty_iff_forall_notMem.1 h' ⟨_, hpole⟩ (mem_univ _)

/-! ### Collars -/

/-- Example.  The theta graph with its prism ribbon has a collar. -/
theorem exists_hasCollar_theta :
    ∃ Γ : KnottedTrivalentGraph, Γ.HasCollar ∧ Γ.nV = 2 ∧ Γ.nE = 3 ∧ Γ.nC = 0 ∧
      (∀ v p, Γ.disc v p = stereoInv !₂[(p : ℝ × ℝ).1, (p : ℝ × ℝ).2, 4 * ((v : ℕ) : ℝ)]) ∧
      ∀ i q, ∃ x y : ℝ, max |x| |y| = 1 ∧ Γ.band i q = stereoInv !₂[x, y, 4 * (q.1 : ℝ)] :=
  ⟨KTG.prismTheta, KTG.hasCollar_prismTheta, rfl, rfl, rfl, KTG.prismTheta_disc,
    KTG.prismTheta_band⟩

/-- Example.  The flat unknot has a collar. -/
theorem exists_hasCollar_flat_unknot :
    ∃ Γ : KnottedTrivalentGraph, Γ.HasCollar ∧ Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1 ∧
      (∀ j, Γ.twist j = 1) ∧ ∀ j q, (Γ.ring j q : EuclideanSpace ℝ (Fin 4)) 2 = 0 :=
  ⟨KTG.flatUnknot, KTG.hasCollar_flatUnknot, rfl, rfl, rfl, KTG.flatUnknot_twist,
    KTG.flatUnknot_ring_apply_two⟩

/-- Example.  There is a Möbius band with a collar: a graph without vertices whose one closed band
has the sign `-1`. -/
theorem exists_hasCollar_moebius :
    ∃ Γ : KnottedTrivalentGraph, Γ.HasCollar ∧ Γ.nV = 0 ∧ Γ.nE = 0 ∧ Γ.nC = 1 ∧
      ∀ j, Γ.twist j = -1 :=
  KTG.exists_moebius

/-- Property.  In a graph with a collar the disc of a vertex is the middle slice of an embedded solid
cylinder, the square times the interval of heights. -/
theorem HasCollar.exists_isClosedEmbedding_disc {Γ : KnottedTrivalentGraph} (h : Γ.HasCollar)
    (v : Fin Γ.nV) :
    ∃ D : C(closedBall (0 : ℝ × ℝ) 1 × Icc (-1 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsClosedEmbedding D ∧ ∀ p, D (p, ⟨0, by norm_num⟩) = Γ.disc v p := by
  obtain ⟨D, B, R, hD, -, -, -, hd, -, -, hinj⟩ := h
  have hc : Continuous fun q : closedBall (0 : ℝ × ℝ) 1 × Icc (-1 : ℝ) 1 =>
      D v ((q.1 : ℝ × ℝ), (q.2 : ℝ)) :=
    (hD v).comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
  refine ⟨⟨_, hc⟩, hc.isClosedEmbedding fun q q' hq => ?_, fun p => hd v p⟩
  have := hinj (x₁ := (Sum.inl v, ((q.1 : ℝ × ℝ), (q.2 : ℝ))))
    (x₂ := (Sum.inl v, ((q'.1 : ℝ × ℝ), (q'.2 : ℝ)))) ⟨q.1.2, q.2.2⟩ ⟨q'.1.2, q'.2.2⟩ hq
  simp only [Prod.mk.injEq, true_and] at this
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

/-! ### The library's ribbon graphs in any space -/

/-- Link.  A ribbon trivalent graph in a space `X`, in the library's form
`RibbonTrivalentGraph X`, and a continuous injective map of `X` into the 3-sphere that makes the
ribbon locally planar and its pieces piecewise smoothly immersed give a knotted trivalent graph with a collar and with as many vertices,
edges and closed components, whose discs are the images of the given discs and whose ribbon is
the image of the given ribbon. -/
theorem exists_of_ambient {X : Type*} [TopologicalSpace X] (Γ : RibbonTrivalentGraph X)
    (f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hf : Continuous f)
    (hi : Function.Injective f) (hp : IsLocallyPlanar (f '' Γ.ribbon))
    (hs : KTG.PiecesImmersed Γ f) :
    ∃ Γ' : Knot.KnottedTrivalentGraph, Γ'.HasCollar ∧ Γ'.nV = Γ.nV ∧ Γ'.nE = Γ.nE ∧
      Γ'.nC = Γ.nC ∧ ⋃ v, range (Γ'.disc v) = f '' Γ.discs ∧
      (⋃ v, range (Γ'.disc v)) ∪ (⋃ i, range (Γ'.band i)) ∪ ⋃ j, range (Γ'.ring j) =
        f '' Γ.ribbon :=
  ⟨KTG.ofAmbient Γ f hf hi hp hs, KTG.hasCollar_ofAmbient Γ f hf hi hp hs, rfl, rfl, rfl,
    KTG.iUnion_range_ofAmbient_disc Γ f hf hi hp hs,
    KTG.ribbon_ofAmbient Γ f hf hi hp hs⟩

/-- Link.  A ribbon trivalent graph in the 3-sphere in the library's form
`RibbonTrivalentGraph.Sphere` whose ribbon is locally planar, with piecewise smoothly immersed
pieces, is a knotted trivalent graph with a
collar, with the same discs and the same ribbon. -/
theorem exists_of_sphere (Γ : RibbonTrivalentGraph.Sphere) (hp : IsLocallyPlanar Γ.ribbon)
    (hs : KTG.PiecesImmersed Γ id) :
    ∃ Γ' : Knot.KnottedTrivalentGraph, Γ'.HasCollar ∧ Γ'.nV = Γ.nV ∧ Γ'.nE = Γ.nE ∧
      Γ'.nC = Γ.nC ∧ ⋃ v, range (Γ'.disc v) = Γ.discs ∧
      (⋃ v, range (Γ'.disc v)) ∪ (⋃ i, range (Γ'.band i)) ∪ ⋃ j, range (Γ'.ring j) =
        Γ.ribbon := by
  obtain ⟨Γ', ht, hV, hE, hC, hd, hr⟩ :=
    exists_of_ambient Γ id continuous_id Function.injective_id (by rwa [image_id]) hs
  exact ⟨Γ', ht, hV, hE, hC, by rw [hd, image_id], by rw [hr, image_id]⟩

end Knot.KnottedTrivalentGraph
