/-
The shape of a dual graph and the conditions on it at a point of the bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.CoordinateDeriv

/-!
# The shape of a dual graph

A graph is dual to a triangulation when it has the shape of the dual graph and the colours of
one.  The conditions of the shape on a ribbon are conditions on its points in the bordism, with
their velocity and framing there: they do not see the drawing, so they can be carried along
embeddings of bordisms and compared between drawings of one graph.

## Main definitions

* `FieldTheoryResults.Orbifold.IsDualShape`: the conditions of a dual graph but the colours of coupons.
* `FieldTheoryResults.Orbifold.IsDualPoint`: the conditions at a point of a ribbon, in the bordism.
* `FieldTheoryResults.Orbifold.ribbonSet`, `FieldTheoryResults.Orbifold.couponSet`: ribbons and coupons there.

## Main results

* `FieldTheoryResults.Orbifold.isDualGraph_iff`: a dual graph is a shape with the colours.
* `FieldTheoryResults.Orbifold.IsDualShape.isDualPoint`: the conditions hold at every point.
* `FieldTheoryResults.Orbifold.isDualShape_of_isDualPoint`: they suffice.
* `FieldTheoryResults.Orbifold.IsDualShape.annular_eq_false`: there are no annuli.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

section Point

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y}

/-- The coordinates of a point at the vertices of a tetrahedron, in increasing order. -/
def tetraCoord (t : BordismTriangulation W τ τ') (s : t.toTriangulation.Simplex 3)
    (x : W.carrier) (j : Fin 4) : ℝ :=
  coordinates t.toTriangulation x (s.vertex j)

/-- The velocities of these coordinates along a tangent vector, within the tetrahedron. -/
def tetraDeriv (t : BordismTriangulation W τ τ') (s : t.toTriangulation.Simplex 3)
    (x : W.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) x) (j : Fin 4) : ℝ :=
  coordDeriv (𝓡∂ (2 + 1)) t.toTriangulation s.1 x v (s.vertex j)

/-- A point `x` with velocity `v` and framing `n`, on a ribbon with points `A` of the triangle
`f`, satisfies the conditions of a dual graph whose coupons are the sets `K`. -/
def IsDualPoint (t : BordismTriangulation W τ τ') (f : t.toTriangulation.Simplex 2)
    (x : W.carrier) (v n : TangentSpace (𝓡∂ (2 + 1)) x) (A : Set W.carrier)
    (K : t.toTriangulation.Simplex 3 → Set W.carrier) : Prop :=
  IsInStar f.1 (coordinates t.toTriangulation x) ∧
  (∃ s : t.toTriangulation.Simplex 3, f.1 ⊆ s.1 ∧ x ∈ t.toTriangulation.simplex s.1) ∧
  ∀ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = f →
    x ∈ t.toTriangulation.simplex s.1 →
    AccPt x (𝓟 (A ∩ t.toTriangulation.simplex s.1)) ∧
    IsTowardsFace (t.sign s) i (tetraCoord t s x) (tetraDeriv t s x v i) ∧
    (∀ y ∈ K s, IsBesideCoupon (tetraCoord t s x) (tetraCoord t s y) (x = y)) ∧
    (IsInStar Finset.univ (tetraCoord t s x) →
      IsFramedBySheets (t.sign s) i (∃ s', x ∈ K s')
        (tetraDeriv t s x v 1, tetraDeriv t s x v 2, tetraDeriv t s x v 3)
        (tetraDeriv t s x n 1, tetraDeriv t s x n 2, tetraDeriv t s x n 3))

end Point

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {X : BordismB R.surface R'.surface}
  (G : DGGPR.CobordismGraph (S := R) (S' := R') X)

/-- The points of a ribbon inside the bordism. -/
def ribbonSet (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) : Set X.carrier :=
  G.chart h '' (G.diagram.strand ρ '' Icc 0 1 ∩ openCube)

/-- A point of a ribbon in the open cube is in the domain of the embedding. -/
theorem strand_mem_nhd (ρ : Fin G.diagram.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube) : G.diagram.strand ρ u ∈ G.nhd :=
  G.support_subset_nhd ⟨G.diagram.strand_mem_support ρ hu, hc⟩

/-- A point of a coupon is in the domain of the embedding. -/
theorem plaque_mem_nhd (c : Fin G.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    G.diagram.plaque c q ∈ G.nhd :=
  G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
    G.diagram.plaque_mem_openCube c q hq⟩

/-- The velocity in the bordism of a ribbon. -/
theorem hasMFDerivAt_chart_strand (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) {u : ℝ}
    (hu : G.diagram.strand ρ u ∈ G.nhd) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => G.chart h (G.diagram.strand ρ s)) u
      ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (G.diagram.strand ρ) u))) :=
  ((G.mdifferentiableAt_chart h hu).hasMFDerivAt).comp u
    (((G.diagram.strand_contDiff ρ).differentiable (by simp) u).hasDerivAt.hasFDerivAt).hasMFDerivAt

/-- A point at which the parameters in a set accumulate is a point at which the ribbon does. -/
theorem accPt_ribbonSet (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) {u : ℝ}
    {Z : Set X.carrier} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (hacc : AccPt u (𝓟 {w | w ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ w ∈ openCube ∧
      G.chart h (G.diagram.strand ρ w) ∈ Z})) :
    AccPt (G.chart h (G.diagram.strand ρ u)) (𝓟 (ribbonSet G h ρ ∩ Z)) := by
  rw [accPt_iff_nhds] at hacc ⊢
  intro V hV
  have hcont : ContinuousAt (fun s => G.chart h (G.diagram.strand ρ s)) u :=
    (hasMFDerivAt_chart_strand G h ρ (strand_mem_nhd G ρ hu hc)).continuousAt
  obtain ⟨w, ⟨⟨hwV, hwb⟩, hw, hwc, hwZ⟩, hne⟩ :=
    hacc (((fun s => G.chart h (G.diagram.strand ρ s)) ⁻¹' V) ∩ Metric.ball u (1 / 2))
      (inter_mem (hcont hV) (Metric.ball_mem_nhds u (by norm_num)))
  refine ⟨_, ⟨hwV, ⟨_, ⟨mem_image_of_mem _ hw, hwc⟩, rfl⟩, hwZ⟩, fun e => hne ?_⟩
  have e' := G.injOn_chart h (strand_mem_nhd G ρ hw hwc) (strand_mem_nhd G ρ hu hc) e
  rcases (G.diagram.strand_injective ρ ρ w u hw hu e').2 with e'' | ⟨-, e''⟩
  · exact e''
  · rw [Metric.mem_ball, Real.dist_eq, e''] at hwb
    norm_num at hwb

/-- On a ribbon that is no annulus a point of accumulation is one of parameters. -/
theorem accPt_parameters (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons)
    (hann : G.diagram.graph.annular ρ = false) {u : ℝ} {Z : Set X.carrier}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : G.diagram.strand ρ u ∈ openCube)
    (hacc : AccPt (G.chart h (G.diagram.strand ρ u)) (𝓟 (ribbonSet G h ρ ∩ Z))) :
    AccPt u (𝓟 {w | w ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ w ∈ openCube ∧
      G.chart h (G.diagram.strand ρ w) ∈ Z}) := by
  rw [accPt_iff_nhds] at hacc ⊢
  intro V hV
  obtain ⟨O, hOV, hO, huO⟩ := mem_nhds_iff.1 hV
  have hmem := strand_mem_nhd G ρ hu hc
  -- a neighbourhood in space that the rest of the ribbon avoids
  set K := G.diagram.strand ρ '' (Icc (0 : ℝ) 1 \ O)
  have hK : IsClosed K :=
    ((isCompact_Icc.diff hO).image (G.diagram.strand_contDiff ρ).continuous).isClosed
  have huK : G.diagram.strand ρ u ∉ K := by
    rintro ⟨w, ⟨hw, hwO⟩, e⟩
    rcases (G.diagram.strand_injective ρ ρ w u hw hu e).2 with rfl | ⟨ha, -⟩
    · exact hwO huO
    · simp [hann] at ha
  have hU : G.nhd ∩ Kᶜ ∈ 𝓝 (G.diagram.strand ρ u) :=
    inter_mem (G.isOpen_nhd.mem_nhds hmem) (hK.isOpen_compl.mem_nhds huK)
  have himg : G.chart h '' (G.nhd ∩ Kᶜ) ∈ 𝓝 (G.chart h (G.diagram.strand ρ u)) := by
    rw [← Manifold.map_nhds_eq_of_surjective_mfderiv
      (((G.contMDiffOn_chart h).contMDiffAt (G.isOpen_nhd.mem_nhds hmem)).of_le (by simp))
      (G.bijective_mfderiv_chart h hmem).surjective BoundarylessManifold.isInteriorPoint]
    exact image_mem_map hU
  obtain ⟨_, ⟨⟨z, ⟨hzN, hzK⟩, rfl⟩, ⟨z', ⟨⟨w, hw, rfl⟩, hwc⟩, e⟩, hwZ⟩, hne⟩ := hacc _ himg
  have e' := G.injOn_chart h (strand_mem_nhd G ρ hw hwc) hzN e
  refine ⟨w, ⟨hOV (by_contra fun hwO => hzK ⟨w, ⟨hw, hwO⟩, e'⟩), hw, hwc, by rw [e]; exact hwZ⟩,
    fun hwu => hne ?_⟩
  rw [← e, hwu]

variable {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation X τ τ'}

/-- The coupons of a tetrahedron inside the bordism. -/
def couponSet (h : G.nhd.Nonempty)
    (couponAt : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) : Set X.carrier :=
  {y | ∃ c, couponAt c = s ∧ y ∈ G.chart h '' (G.diagram.plaque c '' unitSquare)}

variable {G}

/-- The rate of change of a coordinate along a ribbon within a tetrahedron. -/
theorem hasDerivWithinAt_tetraCoord (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons)
    (s : t.toTriangulation.Simplex 3) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) :
    HasDerivWithinAt (fun w => tetraCoord t s (G.chart h (G.diagram.strand ρ w)) j)
      (tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u)) j)
      {w | G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1} u := by
  have h1 := hasMFDerivWithinAt_coordinates t.isOfClass s.2.1
    (by rw [s.2.2]; simp) hs
  set P := {w | G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1}
  have h2 := HasMFDerivWithinAt.comp u h1
    ((hasMFDerivAt_chart_strand G h ρ (strand_mem_nhd G ρ hu hc)).hasMFDerivWithinAt (s := P))
    fun w hw => Set.mem_preimage.2 hw
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (s.vertex j)).hasFDerivAt
    |>.comp_hasFDerivWithinAt u (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h2)
  refine h3.hasDerivWithinAt.congr_deriv ?_
  show coordDeriv _ _ _ _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) _
    ((1 : ℝ) • deriv (G.diagram.strand ρ) u)) _ = _
  rw [one_smul]
  rfl

/-- A point of a ribbon is on a coupon in space when it is in the bordism. -/
theorem exists_mem_couponSet_iff (h : G.nhd.Nonempty)
    {couponAt : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3}
    (ρ : Fin G.diagram.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : G.diagram.strand ρ u ∈ openCube) :
    (∃ s', G.chart h (G.diagram.strand ρ u) ∈ couponSet G h couponAt s') ↔
      ∃ c, G.diagram.strand ρ u ∈ G.diagram.plaque c '' unitSquare := by
  constructor
  · rintro ⟨-, c, rfl, _, ⟨q, hq, rfl⟩, e⟩
    exact ⟨c, q, hq, G.injOn_chart h (plaque_mem_nhd G c hq) (strand_mem_nhd G ρ hu hc) e⟩
  · rintro ⟨c, hq⟩
    exact ⟨_, c, rfl, mem_image_of_mem _ hq⟩

end Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- The graph `G` has the shape of the graph dual to `t`, its ribbons and coupons being those of
the triangles and tetrahedra given by `ribbonAt` and `couponAt`: all conditions of a dual graph
but the colours of the coupons. -/
structure IsDualShape (t : BordismTriangulation W τ τ')
    (G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) : Prop where
  /-- All ribbons have the colour `T`. -/
  colour : ∀ ρ, G.diagram.colouring.ribbon ρ = D.T
  /-- The legs of a coupon are the lines to the faces, in their order and directions. -/
  legs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => ribbonAt b.1) =
      (legFaces (t.sign (couponAt c)) top).map (couponAt c).face ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true
  /-- Coupons lie across their tetrahedra. -/
  across : ∀ (h : G.nhd.Nonempty) (c), IsAcrossTetrahedron (t.sign (couponAt c))
    fun i q => D.localCoord t G h (couponAt c) i (G.diagram.plaque c q)
  /-- A ribbon stays in the star of its triangle. -/
  inStar : ∀ (h : G.nhd.Nonempty) (ρ), ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
    IsInStar (ribbonAt ρ).1
        (coordinates t.toTriangulation (G.chart h (G.diagram.strand ρ u))) ∧
      ∃ s : t.toTriangulation.Simplex 3, (ribbonAt ρ).1 ⊆ s.1 ∧
        G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1
  /-- In each tetrahedron a ribbon heads for its face, beside the coupon, framed by sheets. -/
  strand : ∀ (h : G.nhd.Nonempty) (ρ) (s : t.toTriangulation.Simplex 3) (i : Fin 4),
    s.face i = ribbonAt ρ →
    let P := {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ u ∈ openCube ∧
      G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1}
    let l := fun j u => D.localCoord t G h s j (G.diagram.strand ρ u)
    ∀ u ∈ P, IsTowardsFace (t.sign s) i (fun j => l j u)
        (outward (G.diagram.graph.dir ρ) * derivWithin (l i) P u) ∧
      (∀ c, couponAt c = s → ∀ q ∈ unitSquare,
        IsBesideCoupon (fun j => l j u) (fun j => D.localCoord t G h s j (G.diagram.plaque c q))
          (G.diagram.strand ρ u = G.diagram.plaque c q)) ∧
      (IsInStar Finset.univ (fun j => l j u) →
        let d := coordVelocity (D.localCoord t G h s) (G.diagram.strand ρ u)
        IsFramedBySheets (t.sign s) i
          (∃ c, G.diagram.strand ρ u ∈ G.diagram.plaque c '' unitSquare)
          (outward (G.diagram.graph.dir ρ) • d (deriv (G.diagram.strand ρ) u))
          (d (G.diagram.framing ρ u)))

/-- **A dual graph is a graph of the shape with the colours of some owners.** -/
theorem isDualGraph_iff {t : BordismTriangulation W τ τ'}
    {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W} :
    D.IsDualGraph t G ↔ ∃ ribbonAt couponAt,
      IsDualShape t G ribbonAt couponAt ∧ ∃ owner, (∀ e, e.1 ⊆ (owner e).1) ∧
        ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
          D.tetrahedronLabel t owner (couponAt c) := by
  constructor
  · rintro ⟨r, c, o, ho, hr, hc, hl, ha, hi, hs⟩
    exact ⟨r, c, ⟨hr, hl, ha, hi, hs⟩, o, ho, hc⟩
  · rintro ⟨r, c, h, o, ho, hc⟩
    exact ⟨r, c, o, ho, h.colour, hc, h.legs, h.across, h.inStar, h.strand⟩

section Compare

variable {t : BordismTriangulation W τ τ'}
  {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}

/-- The rate of change of a local coordinate along a ribbon of a dual graph. -/
theorem hasDerivWithinAt_localCoord (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons)
    (s : t.toTriangulation.Simplex 3) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) :
    HasDerivWithinAt (fun w => D.localCoord t G h s j (G.diagram.strand ρ w))
      (tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u)) j)
      {w | G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1} u :=
  hasDerivWithinAt_tetraCoord h ρ s j hu hc hs

/-- The derivatives of the coordinates in space at a point inside a tetrahedron. -/
theorem coordVelocity_localCoord (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd)
    (hs : G.chart h p ∈ t.toTriangulation.simplex s.1)
    (hpos : IsInStar Finset.univ (tetraCoord t s (G.chart h p))) (v : ℝ × ℝ × ℝ) :
    coordVelocity (D.localCoord t G h s) p v =
      (tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v) 1,
       tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v) 2,
       tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v) 3) := by
  have hpos' : ∀ a ∈ s.1, 0 < coordinates t.toTriangulation (G.chart h p) a := fun a ha => by
    obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = a := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha
    exact hpos j (Finset.mem_univ j)
  have h1 := hasMFDerivAt_coordinates t.isOfClass s.2.1 (by rw [s.2.2]; simp) hs hpos'
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1
    (h1.comp p (G.mdifferentiableAt_chart h hp).hasMFDerivAt)
  have h3 : ∀ j, fderiv ℝ (D.localCoord t G h s j) p v =
      tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v) j := fun j => by
    have h4 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (s.vertex j)).hasFDerivAt.comp
      p h2
    rw [show D.localCoord t G h s j = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (s.vertex j)) ∘ (coordinates t.toTriangulation ∘ G.chart h) from rfl, h4.fderiv]
    rfl
  exact Prod.ext (h3 1) (Prod.ext (h3 2) (h3 3))

variable {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- In a graph of dual shape the parameters in a tetrahedron through the triangle of a ribbon
accumulate at each of them. -/
theorem accPt_parameters_of_deriv (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    (ρ : Fin G.diagram.graph.ribbons) {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = ribbonAt ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube)
    (hs : G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) :
    AccPt u (𝓟 {w | w ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ w ∈ openCube ∧
      G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1}) := by
  by_contra hn
  have h3 := (hG.strand h ρ s i hi u ⟨hu, hc, hs⟩).1.2.2
  rw [derivWithin_zero_of_not_accPt hn] at h3
  simp at h3

/-- **The points of a graph of dual shape satisfy the conditions.** -/
theorem IsDualShape.isDualPoint (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    (ρ : Fin G.diagram.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand ρ u ∈ openCube) :
    IsDualPoint t (ribbonAt ρ) (G.chart h (G.diagram.strand ρ u))
      (outward (G.diagram.graph.dir ρ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)
        (G.diagram.framing ρ u))
      (ribbonSet G h ρ) (couponSet G h couponAt) := by
  refine ⟨(hG.inStar h ρ u hu hc).1, (hG.inStar h ρ u hu hc).2, fun s i hi hs => ?_⟩
  obtain ⟨ht, hb, hf⟩ := hG.strand h ρ s i hi u ⟨hu, hc, hs⟩
  have hacc := accPt_parameters_of_deriv hG h ρ hi hu hc hs
  have hd := ((hasDerivWithinAt_localCoord h ρ s i hu hc hs).mono fun w hw => hw.2.2).derivWithin
    (uniqueDiffWithinAt_iff_accPt.2 hacc)
  refine ⟨accPt_ribbonSet G h ρ hu hc hacc, ⟨ht.1, ht.2.1, ?_⟩, ?_, fun hpos => ?_⟩
  · refine lt_of_lt_of_eq (lt_of_lt_of_eq ht.2.2 (congrArg _ (congrArg _ hd))) ?_
    rw [tetraDeriv, tetraDeriv, map_smul]
    rfl
  · rintro _ ⟨c, hcs, _, ⟨q, hq, rfl⟩, rfl⟩ e₁ e₂
    rw [hb c hcs q hq e₁ e₂]
  · have hd' := coordVelocity_localCoord h s (strand_mem_nhd G ρ hu hc) hs hpos
    obtain ⟨h1, h2⟩ := hf hpos
    simp only [hd', Prod.smul_mk] at h1 h2
    refine ⟨?_, fun hk => ?_⟩
    · simp [tetraDeriv, map_smul] at h1 ⊢
      exact h1
    · have h3 := h2 ((exists_mem_couponSet_iff h ρ hu hc).1 hk)
      simp [tetraDeriv, map_smul] at h3 ⊢
      exact h3

/-- **A graph whose points satisfy the conditions has the dual shape.** -/
theorem isDualShape_of_isDualPoint (hcol : ∀ ρ, G.diagram.colouring.ribbon ρ = D.T)
    (hann : ∀ ρ, G.diagram.graph.annular ρ = false)
    (hlegs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => ribbonAt b.1) =
        (legFaces (t.sign (couponAt c)) top).map (couponAt c).face ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true)
    (hacross : ∀ (h : G.nhd.Nonempty) (c), IsAcrossTetrahedron (t.sign (couponAt c))
      fun i q => D.localCoord t G h (couponAt c) i (G.diagram.plaque c q))
    (hpt : ∀ (h : G.nhd.Nonempty) (ρ), ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
      IsDualPoint t (ribbonAt ρ) (G.chart h (G.diagram.strand ρ u))
        (outward (G.diagram.graph.dir ρ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
          (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ u)
          (G.diagram.framing ρ u))
        (ribbonSet G h ρ) (couponSet G h couponAt)) :
    IsDualShape t G ribbonAt couponAt := by
  refine ⟨hcol, hlegs, hacross, fun h ρ u hu hc => ⟨(hpt h ρ u hu hc).1, (hpt h ρ u hu hc).2.1⟩,
    fun h ρ s i hi u ⟨hu, hc, hs⟩ => ?_⟩
  obtain ⟨hA, ht, hb, hf⟩ := (hpt h ρ u hu hc).2.2 s i hi hs
  have hd := ((hasDerivWithinAt_localCoord h ρ s i hu hc hs).mono fun w hw => hw.2.2).derivWithin
    (uniqueDiffWithinAt_iff_accPt.2 (accPt_parameters G h ρ (hann ρ) hu hc hA))
  refine ⟨⟨ht.1, ht.2.1, ?_⟩, fun c hcs q hq e₁ e₂ => ?_, fun hpos => ?_⟩
  · rw [hd]
    refine lt_of_lt_of_eq ht.2.2 ?_
    rw [tetraDeriv, tetraDeriv, map_smul]
    rfl
  · exact G.injOn_chart h (strand_mem_nhd G ρ hu hc) (plaque_mem_nhd G c hq)
      (hb _ ⟨c, hcs, _, mem_image_of_mem _ hq, rfl⟩ e₁ e₂)
  · have hd' := coordVelocity_localCoord h s (strand_mem_nhd G ρ hu hc) hs hpos
    obtain ⟨h1, h2⟩ := hf hpos
    simp only [hd', Prod.smul_mk]
    refine ⟨?_, fun hk => ?_⟩
    · simp [tetraDeriv, map_smul] at h1 ⊢
      exact h1
    · have h3 := h2 ((exists_mem_couponSet_iff h ρ hu hc).2 hk)
      simp [tetraDeriv, map_smul] at h3 ⊢
      exact h3

/-- **A graph of dual shape has no annuli**: the coordinate that a ribbon drives up or down
would have a maximum along a closed one. -/
theorem IsDualShape.annular_eq_false (hG : IsDualShape t G ribbonAt couponAt)
    (ρ : Fin G.diagram.graph.ribbons) : G.diagram.graph.annular ρ = false := by
  by_contra hann
  rw [Bool.not_eq_false] at hann
  have hcube : ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube := fun u hu =>
    G.diagram.strand_mem_openCube ρ u hu fun e he => by simp [he.1] at hann
  have hper := (G.diagram.annular_periodic ρ hann).1
  have h : G.nhd.Nonempty := ⟨_, strand_mem_nhd G ρ (left_mem_Icc.2 zero_le_one)
    (hcube 0 (left_mem_Icc.2 zero_le_one))⟩
  -- every parameter is one of `[0, 1]` up to the period
  have hmod : ∀ w : ℝ, G.diagram.strand ρ (Int.fract w) = G.diagram.strand ρ w := fun w => by
    rw [show Int.fract w = w - (⌊w⌋ : ℝ) * 1 from (mul_one (⌊w⌋ : ℝ)).symm ▸ rfl]
    exact hper.sub_int_mul_eq ⌊w⌋
  have hI : ∀ w : ℝ, Int.fract w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨Int.fract_nonneg w, (Int.fract_lt_one w).le⟩
  have hcont : Continuous fun w => G.chart h (G.diagram.strand ρ w) :=
    continuous_iff_continuousAt.2 fun w => (hasMFDerivAt_chart_strand G h ρ
      (hmod w ▸ strand_mem_nhd G ρ (hI w) (hcube _ (hI w)))).continuousAt
  obtain ⟨s, hfs, hs0⟩ := (hG.inStar h ρ 0 (left_mem_Icc.2 zero_le_one)
    (hcube 0 (left_mem_Icc.2 zero_le_one))).2
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hfs
  set l : ℝ → ℝ := fun w => D.localCoord t G h s i (G.diagram.strand ρ w) with hl
  have hlc : Continuous l :=
    (continuous_apply _).comp (continuous_coordinates.comp hcont)
  set P := {w | w ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ w ∈ openCube ∧
    G.chart h (G.diagram.strand ρ w) ∈ t.toTriangulation.simplex s.1} with hP
  have hclosed : IsClosed (t.toTriangulation.simplex s.1) := by
    rw [show t.toTriangulation.simplex s.1 = coordinates t.toTriangulation ⁻¹'
      AbstractSimplicialComplex.closedFace s.1 from Set.ext fun _ => mem_simplex_iff]
    exact (AbstractSimplicialComplex.isClosed_closedFace _).preimage continuous_coordinates
  have hPeq : P = Icc (0 : ℝ) 1 ∩
      (fun w => G.chart h (G.diagram.strand ρ w)) ⁻¹' t.toTriangulation.simplex s.1 :=
    Set.ext fun w => ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hcube w hw.1, hw.2⟩⟩
  obtain ⟨u, huP, hmax⟩ := (hPeq ▸ isCompact_Icc.inter_right (hclosed.preimage hcont) :
    IsCompact P).exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one,
      hcube 0 (left_mem_Icc.2 zero_le_one), hs0⟩ hlc.continuousOn
  obtain ⟨hu, hc, hs⟩ := huP
  have hx := hG.isDualPoint h ρ hu hc
  obtain ⟨-, ht, -, -⟩ := hx.2.2 s i hi hs
  have hd := hasDerivWithinAt_localCoord h ρ s i hu hc hs
  have hz : tetraDeriv t s _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
      (G.diagram.strand ρ u) (deriv (G.diagram.strand ρ) u)) i = 0 := by
    by_cases h0 : l u = 0
    · -- the coordinate vanishes along the whole of the set
      have hzero : EqOn l (fun _ => (0 : ℝ)) P := fun w hw =>
        le_antisymm (h0 ▸ hmax hw) ((mem_simplex_iff.1 hw.2.2).1.1 _)
      have hacc := accPt_parameters_of_deriv hG h ρ hi hu hc hs
      exact ((hd.mono fun w hw => hw.2.2).derivWithin
        (uniqueDiffWithinAt_iff_accPt.2 hacc)).symm.trans
        ((derivWithin_congr hzero (hzero ⟨hu, hc, hs⟩)).trans (by simp))
    · -- the point is inside the tetrahedron
      have hpos : ∀ a ∈ s.1, 0 < coordinates t.toTriangulation
          (G.chart h (G.diagram.strand ρ u)) a := fun a ha => by
        obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = a := by
          simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha
        rcases eq_or_ne j i with rfl | hj
        · exact lt_of_le_of_ne ((mem_simplex_iff.1 hs).1.1 _) (Ne.symm h0)
        · refine hx.1 _ ?_
          rw [← hi]
          exact Finset.mem_erase.2
            ⟨fun e => hj (s.vertex.injective e), Finset.orderEmbOfFin_mem _ _ _⟩
      have hnhd : (fun w => G.chart h (G.diagram.strand ρ w)) ⁻¹'
          t.toTriangulation.simplex s.1 ∈ 𝓝 u :=
        hcont.continuousAt (simplex_mem_nhds t.isOfClass s.2.1 (by rw [s.2.2]; simp) hs hpos)
      have hloc : IsLocalMax l u := by
        filter_upwards [hnhd] with w hw
        show D.localCoord t G h s i (G.diagram.strand ρ w) ≤ l u
        rw [← hmod w]
        refine hmax ⟨hI w, hcube _ (hI w), ?_⟩
        rw [hmod w]
        exact hw
      exact hloc.hasDerivAt_eq_zero (hd.hasDerivAt hnhd)
  have h3 := ht.2.2
  rw [tetraDeriv, map_smul, Pi.smul_apply] at h3
  rw [tetraDeriv] at hz
  simp [hz] at h3

end Compare

end FieldTheoryResults.Orbifold

end
