import Canon.DefectTQFT.Orbifold.DualGraph.EndLines
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.DefectTQFT.Orbifold.DualGraph.Sanity
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DefectTQFT.Orbifold.AlongCoupons
import Canon.Lemmas.DefectTQFT.Orbifold.Networks
import Canon.Lemmas.DefectTQFT.Orbifold.PointedRibbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.OddLines
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal
import Canon.Lemmas.DefectTQFT.Orbifold.Triangles
import Canon.Lemmas.FurtherTheory.DualBall.Triangulation
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Lemmas.ComplementaryLemmas.DualPoints.ReversedOrder

/-!
# Tests for the ribbonisation of the foam dual to a triangulation

The surface has one puncture for every triangle, whose sign is read off the orientation of the
surface; those of the boundary of a tetrahedron, the sphere around a point of a foam, are computed.
The lines of a foam in a bordism leave it at positive punctures and are framed like them.
A ribbonisation has a coupon for the point of every disc and one in every tetrahedron; the lines and
points of the foam alone are none.  In the 3-sphere there are ribbonisations with any networks on
the discs, and in lines graded by `ℤ/2` the three discs at a line have different values.
-/

noncomputable section

namespace DefectTQFT.RibbonisationSanity

open BordismB CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Set SpecialOrbifoldDatum
open DualGraphSanity FurtherTheory.SignedModel FurtherNotions.DualGraph RelationModel

universe w v u

attribute [local instance] RelationModel.braided RelationModel.rightRigid

section Surface

open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {S : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}

/-- **Every triangle has one puncture**, at its barycentre and with the label of the lines of a
foam, positive exactly when the triangle is negative. -/
theorem existsUnique_mark (s : τ.toTriangulation.Simplex 2) :
    ∃! p, p ∈ (surfaceWithDualPoints D S τ).marks ∧ τ.toTriangulation.IsBarycentre s.1 p.pt ∧
      p.colour = D.T ∧ (p.positive = true ↔ τ.sign s = -1) := by
  refine ⟨_, ⟨⟨s, rfl⟩, isBarycentre_dualMark oddDatum s, rfl, decide_eq_true_iff⟩, ?_⟩
  rintro _ ⟨⟨r, rfl⟩, hr, -⟩
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hr)
  rfl

/-- **The framing of a puncture** is the velocity of the line through the barycentre on which the
coordinate of the lowest vertex falls and that of the highest one grows. -/
theorem framing_of_mem_marks (s : τ.toTriangulation.Simplex 2) {p : DGGPR.MarkedPoint C S.surface}
    (hp : p ∈ (surfaceWithDualPoints D S τ).marks) (hs : τ.toTriangulation.IsBarycentre s.1 p.pt)
    {c : ℝ → S.surface.carrier} (hc : ∀ u ∈ Icc (-1 / 3 : ℝ) (1 / 3),
      coordinates τ.toTriangulation (c u) = Pi.single (s.vertex 0) (1 / 3 - u) +
        Pi.single (s.vertex 1) (1 / 3) + Pi.single (s.vertex 2) (1 / 3 + u)) :
    (⟨c 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 1⟩ : TangentBundle (𝓡 2) S.surface.carrier) =
      ⟨p.pt, p.vec⟩ := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hs)
  have h : ∀ u ∈ Icc (-1 / 3 : ℝ) (1 / 3), c u = triangleLine r u := fun u hu =>
    τ.toTriangulation.toHomeomorph.symm.injective
      (Subtype.ext ((hc u hu).trans (coordinates_triangleLine r hu).symm))
  have h0 : c =ᶠ[nhds 0] triangleLine r := Filter.eventually_of_mem
    (Icc_mem_nhds (by norm_num) (by norm_num)) h
  exact Bundle.TotalSpace.ext h0.eq_of_nhds
    (heq_of_eq (DFunLike.congr_fun h0.mfderiv_eq (1 : ℝ)))

open Module FieldTheoryResults.Orbifold in
/-- A triangle is positive exactly when the directions at its barycentre from its lowest vertex to
the other two are a positive basis. -/
theorem sign_eq_one_iff {s : τ.toTriangulation.Simplex 2}
    {b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (triangleLine s 0))}
    (hb : ∀ i, mfderiv (𝓡 2) 𝓘(ℝ, Fin τ.toTriangulation.numVertices → ℝ)
      (coordinates τ.toTriangulation) (triangleLine s 0) (b i) =
        Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1) :
    τ.sign s = 1 ↔ (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      S.surface.orientation.toFun (triangleLine s 0) := by
  obtain ⟨A, hA, -, hm⟩ := hasMFDerivAt_coordinates_triangleLine s
  obtain ⟨x, hx, h⟩ : ∃ x : stdSimplex ℝ (Fin 3),
      x.1 = ![1 / 3 - max (-1 / 3) (min (1 / 3) 0), 1 / 3, 1 / 3 + max (-1 / 3) (min (1 / 3) 0)] ∧
        triangleLine s 0 = s.toSingular x := ⟨⟨_, _⟩, rfl, rfl⟩
  generalize triangleLine s 0 = m at *
  subst h
  obtain ⟨G, L, -, -, -, hG, -, hL, -⟩ := τ.isOfClass.exists_chartFun ⟨stdSimplex.map s.vertex x,
    τ.toTriangulation.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) _⟩
    s.2.1 (AbstractSimplicialComplex.map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _) _)
  have hL' : HasFDerivWithinAt G L (AbstractSimplicialComplex.closedFace s.1)
      (coordinates τ.toTriangulation (s.toSingular x)) := by
    rw [show coordinates τ.toTriangulation (s.toSingular x) = stdSimplex.map s.vertex x from
      congrArg Subtype.val (τ.toTriangulation.toHomeomorph.symm_apply_apply _)]
    exact hL
  have h : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) (s.toSingular x))
      (s.toSingular x) (L.comp A) :=
    ((hL'.hasMFDerivWithinAt.comp _ hA.hasMFDerivWithinAt
      (show τ.toTriangulation.simplex s.1 ⊆ _ ⁻¹' _ from
        fun q => mem_simplex_iff.1)).hasMFDerivAt hm).congr_of_eventuallyEq
      (Filter.eventually_of_mem hm fun q hq => by
        refine Eq.trans ?_ (hG _ (mem_simplex_iff.1 hq)).symm
        rw [Homeomorph.apply_symm_apply]
        rfl)
  have h' := hasMFDerivAt_unique h ((hasMFDerivAt_extChartAt (mem_chart_source _ _)).congr_mfderiv
    (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)))
  have hb (i : Fin 2) : L (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1) = b i :=
    (congrArg L ((hb i).symm.trans (DFunLike.congr_fun hA.mfderiv (b i)))).trans
      ((DFunLike.congr_fun h' (b i)).trans (tangentCoordChange_self (I := 𝓡 2)
        (x := s.toSingular x) (z := s.toSingular x) (v := (b i : EuclideanSpace ℝ (Fin 2)))
          (mem_extChartAt_source _)))
  have key (c) := τ.isOfClass.sign_eq_of_frame τ.isFundamentalCycle s (b := x) (fun i => by
      rw [show x i = x.1 i from rfl, hx]
      fin_cases i <;> norm_num) hG hL
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)) (fun i k hk => by
      rw [Basis.reindex_apply, ← hb, ← Fin.ext (a := k) (b := Fin.succ _) (by simpa using hk)]) c
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) (s.toSingular x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  rcases (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation.eq_or_eq_neg
    (S.surface.orientation.toFun (s.toSingular x)) (Fintype.card_fin _) with h | h
  · exact iff_of_true (key 1 (Or.inl ⟨h, rfl⟩)) h
  · rw [key (-1) (Or.inr ⟨h, rfl⟩), h]
    exact iff_of_false (by decide) (Module.Ray.ne_neg_self _).symm

/-- **The sign of a puncture.**  It is negative exactly when the directions from the lowest vertex
of its triangle to the middle one and to the highest one, its framing, are a positive basis. -/
theorem negative_iff_orientation {s : τ.toTriangulation.Simplex 2}
    {p : DGGPR.MarkedPoint C S.surface} (hp : p ∈ (surfaceWithDualPoints D S τ).marks)
    (hs : τ.toTriangulation.IsBarycentre s.1 p.pt)
    {b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.pt)}
    (h₀ : mfderiv (𝓡 2) 𝓘(ℝ, Fin τ.toTriangulation.numVertices → ℝ) (coordinates τ.toTriangulation)
      p.pt (b 0) = Pi.single (s.vertex 1) 1 - Pi.single (s.vertex 0) 1) (h₁ : b 1 = p.vec) :
    p.positive = false ↔ (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      S.surface.orientation.toFun p.pt := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hs)
  obtain ⟨A, hA, hv, -⟩ := hasMFDerivAt_coordinates_triangleLine r
  refine decide_eq_false_iff_not.trans (Int.units_ne_iff_eq_neg.trans
    (sign_eq_one_iff (s := r) fun i => ?_))
  fin_cases i
  · exact h₀
  · exact hA.mfderiv ▸ (congrArg A h₁).trans hv

/-- There are as many punctures as triangles. -/
theorem ncard_marks :
    (surfaceWithDualPoints D S τ).marks.ncard = Nat.card (τ.toTriangulation.Simplex 2) := by
  have h : Function.Injective fun s => dualPuncture τ s D.T :=
    fun s r h => triangleLine_zero_injective (congrArg DGGPR.MarkedPoint.pt h)
  exact (Set.ncard_range_of_injective h).trans rfl

/-- These are the surfaces of `SpecialOrbifoldDatum.dualSurface`. -/
theorem surfaceWithDualPoints_eq_dualSurface :
    surfaceWithDualPoints D S τ = D.dualSurface S τ := rfl

/-- The surface and the Lagrangian subspace are kept. -/
theorem toExtendedSurface_surfaceWithDualPoints :
    (surfaceWithDualPoints D S τ).toExtendedSurface = S := rfl

/-- The empty surface has no punctures. -/
theorem surfaceWithDualPoints_empty (τ : OrderedTriangulation ExtendedSurface.empty.surface) :
    surfaceWithDualPoints D ExtendedSurface.empty τ = DGGPR.DecoratedSurface.empty := by
  have h : (surfaceWithDualPoints D ExtendedSurface.empty τ).marks = ∅ :=
    Set.eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt
  simp only [surfaceWithDualPoints, DGGPR.DecoratedSurface.empty] at h ⊢
  congr

/-- **The boundary of a tetrahedron.**  For the tetrahedron with the vertices `(-1, -1, -1)`, `e₀`,
`e₁`, `e₂`, seen on the unit sphere, there are four punctures, opposite to these vertices, with the
following places, framings, signs and colours. -/
theorem marks_tetrahedron :
    inSpace '' (surfaceWithDualPoints D sphereSurface SphereModel.surface).marks =
      {((√3)⁻¹ • !₂[1, 1, 1], √3 • !₂[-1, 0, 1], false, D.T),
        (!₂[-1, 0, 0], !₂[0, 3, 6], true, D.T), (!₂[0, -1, 0], !₂[3, 0, 6], false, D.T),
        (!₂[0, 0, -1], !₂[3, 6, 0], true, D.T)} := by
  have h := congrArg (Set.image fun z => (z.1, z.2.1, z.2.2.1, D.T))
    (dualSurface_tetrahedron oddDatum)
  simp only [Set.image_insert_eq, Set.image_singleton] at h
  refine Eq.trans (Set.ext fun z => ⟨?_, ?_⟩) h
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩

/-- **The sphere around a point `α`** of a foam, the boundary of a positive tetrahedron: the
puncture on its face `i` is positive exactly when the line there comes from the top of the coupon
`α`, as on p.14 of crs-orbifolds-reshetikhin-turaev. -/
theorem positive_iff_output {i : Fin 4} {p : DGGPR.MarkedPoint C sphereSurface.surface}
    (hp : p ∈ (surfaceWithDualPoints D sphereSurface SphereModel.surface).marks)
    (hi : SphereModel.surface.toTriangulation.IsBarycentre
      (TriangulationB.simplexBoundaryB.facet i : SphereModel.surface.toTriangulation.Simplex 2).1
      p.pt) : p.positive = true ↔ i ∈ legFaces 1 true := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hi)
  have h : SphereModel.surface.sign (TriangulationB.simplexBoundaryB.facet i) = (-1) ^ (i : ℕ) :=
    TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 2) i
  rw [mem_legFaces_iff, _root_.mul_one, if_pos rfl, ← h]
  exact decide_eq_true_iff

end Surface

section Ends

open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {R R' : BordismB.ExtendedSurface}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}
  {s : t.toTriangulation.Simplex 3} {i : Fin 4}

/-- **Lines that leave a bordism end at positive punctures.**  Let the triangle `r` of the outgoing
end be the face `i` of the tetrahedron `s` and of no other one.  The puncture at `r` is positive
exactly when the line of the foam there comes from the top of the coupon in `s`. -/
theorem positive_iff_leaves {p : DGGPR.MarkedPoint C R'.surface}
    (hp : p ∈ (surfaceWithDualPoints D R' τ').marks) {r : τ'.toTriangulation.Simplex 2}
    (hr : τ'.toTriangulation.IsBarycentre r.1 p.pt)
    (hs : ∀ s' j, (s'.face j).1 = r.1.image t.outVertex ↔ s' = s ∧ j = i) :
    p.positive = true ↔ i ∈ legFaces (t.sign s) true := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hr)
  exact decide_eq_true_iff.trans (mem_legFaces_out_iff hs).symm

/-- In the triangulated ball the triangle `2 < 3 < 4` of the sphere is such a face.  It is positive,
so its puncture is negative and the line there comes in. -/
theorem exists_enters_ball (B : CGP.UnitBall.Model) :
    let t := FurtherTheory.DualBall.triangulation B
    let r : SphereModel.surface.toTriangulation.Simplex 2 := TriangulationB.simplexBoundaryB.facet 0
    ∃ s, (∀ s' j, (s'.face j).1 = r.1.image t.outVertex ↔ s' = s ∧ j = 0) ∧
      0 ∉ legFaces (t.sign s) true := by
  intro t r
  obtain ⟨s, hs⟩ := FurtherTheory.DualBall.exists_face_eq_iff B
  refine ⟨s, hs, fun h => ?_⟩
  have hr : SphereModel.surface.sign r = 1 :=
    (TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 2) 0).trans (pow_zero _)
  exact absurd (hr.symm.trans ((mem_legFaces_out_iff hs).1 h)) (by decide)

/-- **Lines that enter a bordism begin at positive punctures**: that at a triangle of the incoming
end is positive exactly when the line of the foam there goes to the bottom of the coupon in `s`. -/
theorem positive_iff_enters {p : DGGPR.MarkedPoint C R.surface}
    (hp : p ∈ (surfaceWithDualPoints D R τ).marks) {r : τ.toTriangulation.Simplex 2}
    (hr : τ.toTriangulation.IsBarycentre r.1 p.pt)
    (hs : ∀ s' j, (s'.face j).1 = r.1.image t.inVertex ↔ s' = s ∧ j = i) :
    p.positive = true ↔ i ∈ legFaces (t.sign s) false := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hr)
  exact decide_eq_true_iff.trans (mem_legFaces_in_iff hs).symm

/-- **A puncture is framed like the line that ends there**: in the coordinates of the tetrahedron
`s`, where this line runs from the centre to the middle of the face `i`, its framing points to the
front. -/
theorem isInFront_framing {p : DGGPR.MarkedPoint C R'.surface}
    (hp : p ∈ (surfaceWithDualPoints D R' τ').marks) {r : τ'.toTriangulation.Simplex 2}
    (hr : τ'.toTriangulation.IsBarycentre r.1 p.pt) (hs : (s.face i).1 = r.1.image t.outVertex) :
    FurtherTheory.Orbifold.IsInFront i (fun k => if k = i then -3 else 1) fun k =>
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => coordinates t.toTriangulation (W.outEnd x) (s.vertex k))
        p.pt p.vec := by
  obtain ⟨r, rfl⟩ := hp
  obtain rfl := Subtype.ext ((isBarycentre_dualMark_iff oddDatum r).1 hr)
  refine ⟨1, one_pos, 0, 0, ?_⟩
  rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]
  exact funext fun k => mfderiv_coordinates_end (FurtherTheory.isSubtriangulation_out t)
    (Subtype.ext hs) k

end Ends

section Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing of the expression `E` has a coupon with the morphism `g`. -/
def HasCoupon {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) (g : Arrow C) :
    Prop :=
  ∃ w ∈ E.figure.2, w.2 = g

variable {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {g : Arrow C}

theorem HasCoupon.comp_left {E : RibbonDiagramB C X Y} (h : HasCoupon E g)
    (E' : RibbonDiagramB C Y Z) : HasCoupon (E.comp E') g := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, Or.inl ⟨w, hw, rfl⟩, rfl⟩

theorem HasCoupon.comp_right {E' : RibbonDiagramB C Y Z} (h : HasCoupon E' g)
    (E : RibbonDiagramB C X Y) : HasCoupon (E.comp E') g := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, Or.inr ⟨w, hw, rfl⟩, rfl⟩

theorem HasCoupon.tensor_left {E : RibbonDiagramB C X Y} (h : HasCoupon E g)
    (E' : RibbonDiagramB C X' Y') : HasCoupon (E.tensor E') g := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, Or.inl ⟨w, hw, rfl⟩, rfl⟩

theorem HasCoupon.tensor_right {E' : RibbonDiagramB C X' Y'} (h : HasCoupon E' g)
    (E : RibbonDiagramB C X Y) : HasCoupon (E.tensor E') g := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, Or.inr ⟨w, hw, rfl⟩, rfl⟩

theorem hasCoupon_coupon {M : C} (f : M ⟶ M) :
    HasCoupon (RibbonDiagramB.coupon (FreeMonoidalCategory.of (M, true))
      (FreeMonoidalCategory.of (M, true)) f) (Arrow.mk f) :=
  ⟨_, Or.inr rfl, congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id _))⟩

open scoped Manifold in
/-- The coupons of an expression are in every graph that shows it. -/
theorem HasCoupon.exists_mem_figure {E : RibbonDiagramB C X Y} (h : HasCoupon E g)
    {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
    {G : DGGPR.CobordismGraph (S := R) (S' := R') W} {β : ℝ × ℝ × ℝ → W.carrier}
    (hβ : ManifoldFigure.part G.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β E.figure) :
    ∃ w ∈ G.figure.2, w.2 = g := by
  obtain ⟨w, hw, rfl⟩ := h
  have h : (β ∘ w.1, w.2) ∈ (ManifoldFigure.part G.figure (β '' Icc 0 1)).2 := by
    rw [hβ]
    exact ⟨w, hw, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩,
      fun _ _ _ _ h => h⟩
  exact ⟨_, h.1, rfl⟩

/-- **A network with a point has a coupon for it.** -/
theorem hasCoupon_of_isNetwork {A : C} [FrobeniusObj A] {p : A ⟶ A} {N : RibbonDiagramB C X Y}
    {n : ℕ} (h : IsNetwork p N n) : n ≠ 0 → HasCoupon N (Arrow.mk p) := by
  refine h (fun N n => n ≠ 0 → HasCoupon N (Arrow.mk p)) (fun _ h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => hasCoupon_coupon p)
    (fun {X Y Z Q R i j} hQ hR h => ?_) fun {X Y X' Y' Q R i j} hQ hR h => ?_
  · by_cases hi : i = 0
    · exact (hR (by omega)).comp_right _
    · exact (hQ hi).comp_left _
  · by_cases hi : i = 0
    · exact (hR (by omega)).tensor_right _
    · exact (hQ hi).tensor_left _

end Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The coupons of a network are on its line. -/
theorem hasCoupon_lineWithNetworks {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2}
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C (FreeMonoidalCategory.of (D.A, true))
      (FreeMonoidalCategory.of (D.A, true))} {F : t.toTriangulation.Simplex 2} {i : Fin 3}
    (hi : f (F.face i) = F) {x : Arrow C} (hN : HasCoupon (N (F.face i)) x) (L : D.LineLabel) :
    HasCoupon (D.lineWithNetworks t f N L F) x := by
  refine HasCoupon.comp_right (HasCoupon.comp_left ?_ _) _
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  on_goal 1 => refine HasCoupon.comp_left ?_ _
  on_goal 2 => refine HasCoupon.comp_right (HasCoupon.comp_left ?_ _) _
  on_goal 3 => refine HasCoupon.comp_right (HasCoupon.comp_right ?_ _) _
  all_goals
    beta_reduce
    rw [if_pos hi]
  exacts [((hN.tensor_right _).comp_left _).comp_right _,
    ((hN.tensor_left _).comp_left _).comp_right _, ((hN.tensor_right _).comp_left _).comp_right _]

variable {R R' : DGGPR.DecoratedSurface C}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}
  {m : t.toTriangulation.Simplex 2 → D.LineLabel} {g : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
  {a : t.toTriangulation.Simplex 3 → Arrow C} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}

/-- **Every disc has its point**: there is a coupon with its label. -/
theorem exists_coupon_of_disc (h : D.IsRibbonisation t m g a G) (e : t.toTriangulation.Simplex 1) :
    ∃ w ∈ G.figure.2, w.2 = Arrow.mk (g e) := by
  obtain ⟨G₀, line, point, f, N, β, -, -, -, hf, hβ, -, -⟩ := h
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (hf e).1
  have hN : HasCoupon (N ((f e).face i)) (Arrow.mk (g e)) :=
    hi.symm ▸ hasCoupon_of_isNetwork (hf e).2 one_ne_zero
  exact (hasCoupon_lineWithNetworks (congrArg f hi) hN _).exists_mem_figure (hβ (f e)).2.2.2

/-- **Every line of the foam has its label**: the object of every triangle is a colour of the graph.
-/
theorem exists_line_of_triangle (h : D.IsRibbonisation t m g a G)
    (F : t.toTriangulation.Simplex 2) : ∃ z ∈ G.figure.1, z.2.2.2 = (m F).1 := by
  obtain ⟨G₀, line, point, f, N, β, -, -, -, -, hβ, -, -⟩ := h
  obtain ⟨z, hz, hc⟩ : ∃ z ∈ (D.lineWithNetworks t f N (m F) F).figure.1, z.2.2.2 = (m F).1 :=
    ⟨_, Or.inl ⟨((1 / 2, 1 / 2, 0), (0, 0, 1), (1, 0, 0), (m F).1),
      (DGGPR.Spanning.cylinder_point _).ge
        ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, by simp [outward]⟩, rfl⟩, rfl⟩
  exact ⟨_, ((congrArg Prod.fst (hβ F).2.2.2).ge ⟨z, hz, rfl⟩).1, hc⟩

/-- **Every point of the foam has its label**: the morphism of every tetrahedron is on a coupon
inside this tetrahedron. -/
theorem exists_coupon_of_tetrahedron (h : D.IsRibbonisation t m g a G)
    (s : t.toTriangulation.Simplex 3) :
    ∃ w ∈ G.figure.2, w.2 = a s ∧ range w.1 ⊆ t.toTriangulation.simplex s.1 := by
  obtain ⟨G₀, line, point, f, N, β, hs, -, ha, -, hβ, -, hout⟩ := h
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hn : G₀.nhd.Nonempty := ⟨_, G₀.support_subset_nhd
    ⟨Or.inr (mem_iUnion.2 ⟨point.symm s, _, h0, rfl⟩),
      G₀.diagram.plaque_mem_openCube (point.symm s) _ h0⟩⟩
  have hG : (G₀.chart hn ∘ unitSquare.domRestrict (G₀.diagram.plaque (point.symm s)), a s) ∈
      G₀.figure.2 := (G₀.mem_figure_snd_iff _).2 ⟨hn, _, ⟨point.symm s, rfl⟩,
        ((ha _).trans (congrArg a (point.apply_symm_apply s))).symm, Homeomorph.refl _,
        fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
  have hd : ∀ F, ¬ (range (G₀.chart hn ∘ unitSquare.domRestrict
      (G₀.diagram.plaque (point.symm s))) ∩ β F '' Icc 0 1).Nonempty := fun F hF => by
    have := (congrArg Prod.snd (hβ F).2.2.1).le ⟨hG, hF⟩
    obtain ⟨_, h, -⟩ := this
    exact h.elim
  refine ⟨_, ((congrArg Prod.snd hout).ge ⟨hG, _, mem_range_self ⟨0, ⟨le_rfl, zero_le_one⟩,
    le_rfl, zero_le_one⟩, fun h => ?_⟩).1, rfl, ?_⟩
  · obtain ⟨F, hF⟩ := mem_iUnion.1 h
    exact hd F ⟨_, ⟨_, rfl⟩, hF⟩
  rintro _ ⟨q, rfl⟩
  have hq := hs.chart_plaque_mem hn (point.symm s) q.2
  rwa [point.apply_symm_apply] at hq

/-- **The lines at a point of the foam**: the label of a positive tetrahedron goes from the lines of
its faces `2` and `0` to those of its faces `1` and `3`, that of a negative one the other way. -/
theorem ends_of_tetrahedron (h : D.IsRibbonisation t m g a G) (s : t.toTriangulation.Simplex 3) :
    let M (i : Fin 4) := (m (s.face i)).1
    (t.sign s = 1 → (a s).left = M 2 ⊗ M 0 ∧ (a s).right = M 1 ⊗ M 3) ∧
      (t.sign s = -1 → (a s).left = M 1 ⊗ M 3 ∧ (a s).right = M 2 ⊗ M 0) := by
  obtain ⟨G₀, line, point, f, N, β, ⟨φ, r, -, -, -, hlegs, -⟩, hm, ha, -⟩ := h
  have key : ∀ top, G₀.diagram.graph.baseColour G₀.diagram.colouring.ribbon (point.symm s) top =
      tensorList ((legFaces (t.sign s) top).map fun i => (m (s.face i)).1) := fun top => by
    obtain ⟨h1, h2⟩ := hlegs (point.symm s) top
    rw [point.apply_symm_apply] at h1
    replace h1 := h1.trans (List.filter_eq_self.2 fun F _ => decide_eq_true (line.surjective F))
    refine congrArg tensorList ((List.map_congr_left fun b hb => ?_).trans (.trans List.map_map.symm
      ((congrArg (List.map fun F => (m F).1) h1).trans List.map_map)))
    exact (if_pos (h2 b hb)).trans (hm b.1)
  have hs := (ha (point.symm s)).trans (congrArg a (point.apply_symm_apply s))
  have hl : (a s).left = tensorList ((legFaces (t.sign s) false).map fun i => (m (s.face i)).1) :=
    (congrArg Arrow.leftFunc.obj hs).symm.trans (key false)
  have hr : (a s).right = tensorList ((legFaces (t.sign s) true).map fun i => (m (s.face i)).1) :=
    (congrArg Arrow.rightFunc.obj hs).symm.trans (key true)
  constructor <;> intro h <;> rw [h] at hl hr <;> exact ⟨hl, hr⟩

/-- The lines graded by `ℤ/2` have the weights `c` as points of the discs. -/
theorem isCentralEnd_signed (c : Fin 2 → ZMod 4) :
    IsCentralEnd (signed fun a => {(a, c a)} : twoAlg ⟶ twoAlg) := by
  have h7 : IsSigned μ[twoAlg] _ := isSigned_of_isRel (isRel_rel _)
  constructor <;> apply eq_of_isSigned
  all_goals repeat' with_reducible_and_instances (first
    | apply IsSigned.comp
    | apply IsSigned.whiskerLeft
    | apply IsSigned.whiskerRight
    | assumption
    | exact isSigned_signed _)
  all_goals revert c; decide +kernel

/-- **The three discs at a line.**  In the lines graded by `ℤ/2` the pair `(p, q)` is the line at
which sheets of the degrees `p` and `q` join to one of degree `p + q`.  So a network with a point of
the weights `c`, on the disc dual to the edge `12`, `02` or `01` of the triangle `012` of the line,
has the value `i ^ c q`, `i ^ c (p + q)` or `i ^ c p` there. -/
theorem eval_lineWithNetworks_odd {X Y : ClosedOrientedManifold 2} {V : BordismB X Y}
    {ρ : OrderedTriangulation X} {ρ' : OrderedTriangulation Y} (u : BordismTriangulation V ρ ρ')
    {f : u.toTriangulation.Simplex 1 → u.toTriangulation.Simplex 2}
    {F : u.toTriangulation.Simplex 2} {i : Fin 3} (hf : ∀ j, f (F.face j) = F ↔ j = i)
    (c : u.toTriangulation.Simplex 1 → Fin 2 → ZMod 4)
    {N : u.toTriangulation.Simplex 1 → RibbonDiagramB HMat (FreeMonoidalCategory.of (twoAlg, true))
      (FreeMonoidalCategory.of (twoAlg, true))}
    (hN : ∀ e, IsNetwork (signed fun a => {(a, c e a)} : twoAlg ⟶ twoAlg) (N e) 1) :
    RibbonDiagramB.eval (Iso.refl (𝟭 HMat))
        (oddDatum.lineWithNetworks u f N ⟨twoLine, twoBimodule⟩ F) =
      signed (X := twoLine) (Y := twoLine) fun p : Fin 2 × Fin 2 =>
        {(p, ![c (F.face i) p.2, c (F.face i) (p.1 + p.2), c (F.face i) p.1] i)} := by
  obtain ⟨E, hE, h⟩ := oddDatum.exists_lineWithNetworks_eq u f (fun e => isCentralEnd_signed (c e))
    hN ⟨twoLine, twoBimodule⟩ F
  rw [hE]
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  have hj : ∀ j, (if f (F.face j) = F then oddDatum.actOnLine ⟨twoLine, twoBimodule⟩ j
      (signed fun a => {(a, c (F.face j) a)}) else 𝟙 twoLine) = if j = i then signed (X := twoLine)
        (Y := twoLine) fun p : Fin 2 × Fin 2 =>
          {(p, ![c (F.face i) p.2, c (F.face i) (p.1 + p.2), c (F.face i) p.1] i)} else 𝟙 twoLine :=
    fun j => by
      by_cases h : j = i
      · subst h
        rw [if_pos ((hf j).2 rfl), if_pos rfl]
        exact SphereDual.actions_signed (c (F.face j)) j
      · rw [if_neg fun h' => h ((hf j).1 h'), if_neg h]
  refine (congrArg₂ (· ≫ ·) (hj 0) (congrArg₂ (· ≫ ·) (hj 1) (hj 2))).trans ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;> simp

/-- **Any skeleta can be drawn on the discs**: in the 3-sphere with lines of any labels there is a
ribbonisation with the points of any given networks. -/
theorem exists_isRibbonisation_sphere (D : SpecialOrbifoldDatum k θ)
    (m : SphereModel.bordism.toTriangulation.Simplex 2 → D.LineLabel)
    {g : SphereModel.bordism.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {N : SphereModel.bordism.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (g e) (N e) 1)
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun i => (m (s.face i)).1) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun i => (m (s.face i)).1)) :
    ∃ G : DGGPR.CobordismGraph (S := SphereDual.emptySurface (C := C) ∅)
        (S' := SphereDual.emptySurface ∅) (BordismB.sphere 2),
      D.IsRibbonisation (R := SphereDual.emptySurface ∅) (R' := SphereDual.emptySurface ∅)
        SphereModel.bordism m g (fun s => Arrow.mk (f s)) G ∧
      ∀ e, ∀ v ∈ (N e).figure.2, ∃ w ∈ G.figure.2, w.2 = v.2 := by
  obtain ⟨G₀, line, point, hs, hm, ha⟩ :=
    SphereDual.exists_isAlongDual_of_colours ∅ ∅ (fun F => (m F).1) f
  obtain ⟨G, hG, f, hf, hβ⟩ := SphereDual.exists_isRibbonisation_of_isNetwork D
    (R := SphereDual.emptySurface ∅) (R' := SphereDual.emptySurface ∅)
    (a := fun s => Arrow.mk (f s)) hN hs hm ha
  refine ⟨G, hG, fun e v hv => ?_⟩
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (hf e)
  obtain ⟨β, hβ⟩ := hβ (f e)
  have hv' : HasCoupon (N ((f e).face i)) v.2 := hi.symm ▸ ⟨v, hv, rfl⟩
  exact (hasCoupon_lineWithNetworks (congrArg f hi) hv' _).exists_mem_figure hβ

/-- **The lines and points of the foam alone are not enough**: in the 3-sphere they form a graph,
but the discs are missing. -/
theorem exists_not_isRibbonisation (D : SpecialOrbifoldDatum k θ) :
    ∃ (G : DGGPR.CobordismGraph (S := SphereDual.emptySurface (C := C) ∅)
        (S' := SphereDual.emptySurface ∅) (BordismB.sphere 2))
      (line : Fin G.diagram.graph.ribbons ≃ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3),
      IsAlongDual (R := SphereDual.emptySurface ∅) (R' := SphereDual.emptySurface ∅)
        SphereModel.bordism G line point ∧
      ∀ m g a, ¬ D.IsRibbonisation (R := SphereDual.emptySurface ∅)
        (R' := SphereDual.emptySurface ∅) SphereModel.bordism m g a G := by
  obtain ⟨G, line, point, h, -⟩ := SphereDual.exists_isAlongDual_of_colours ∅ ∅
    (fun _ => 𝟙_ C) fun s => eqToHom (by
      rcases Int.units_eq_one_or (SphereModel.bordism.sign s) with h | h <;> rw [h] <;> rfl)
  refine ⟨G, line, point, h, fun m g a hG => ?_⟩
  obtain ⟨f, N, hf, h1⟩ := D.prod_coupon_of_isRibbonisation (fun _ => 2) hG
  rw [point.prod_comp fun _ => 2] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ => two_pos)
    ((_root_.mul_one _).trans h1)
  let e : SphereModel.bordism.toTriangulation.Simplex 1 :=
    ((TriangulationB.simplexBoundaryB.facet (0 : Fin 5) :
      SphereModel.bordism.toTriangulation.Simplex 3).face 0).face 0
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (hf e).1
  have h3 := (Finset.dvd_prod_of_mem _ (Finset.mem_univ (f e))).trans h2.symm.dvd
  refine absurd (Nat.dvd_one.1 ((?_ : 2 ∣ _).trans h3)) (by decide)
  have hi' := congrArg f hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  · refine Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _) _
    beta_reduce
    rw [if_pos hi']
    exact Dvd.intro _ rfl
  · refine Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _) _) _
    beta_reduce
    rw [if_pos hi']
    exact Dvd.intro _ rfl
  · refine Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _) _) _
    beta_reduce
    rw [if_pos hi']
    exact Dvd.intro _ rfl

/-- **The coupons of a ribbonisation of the 3-sphere**, with lines of any labels: the points of the
discs and the points of the foam, of which those of positive tetrahedra go from the lines of the
faces `2` and `0` to those of the faces `1` and `3`. -/
theorem coupons_sphere {m : SphereModel.bordism.toTriangulation.Simplex 2 → oddDatum.LineLabel}
    {g : SphereModel.bordism.toTriangulation.Simplex 1 → (oddDatum.A ⟶ oddDatum.A)}
    {a : SphereModel.bordism.toTriangulation.Simplex 3 → Arrow HMat}
    {G : DGGPR.CobordismGraph (S := SphereDual.emptySurface ∅) (S' := SphereDual.emptySurface ∅)
      (BordismB.sphere 2)}
    (h : oddDatum.IsRibbonisation (R := SphereDual.emptySurface ∅)
      (R' := SphereDual.emptySurface ∅) SphereModel.bordism m g a G) :
    (∀ e, ∃ w ∈ G.figure.2, w.2 = Arrow.mk (g e)) ∧
      ∀ s, SphereModel.bordism.sign s = 1 → (∃ w ∈ G.figure.2, w.2 = a s) ∧
        (a s).left = (m (s.face 2)).1 ⊗ (m (s.face 0)).1 ∧
        (a s).right = (m (s.face 1)).1 ⊗ (m (s.face 3)).1 :=
  ⟨exists_coupon_of_disc h, fun s hs => ⟨(exists_coupon_of_tetrahedron h s).imp fun _ h =>
    ⟨h.1, h.2.1⟩, (ends_of_tetrahedron h s).1 hs⟩⟩

/-- **The foam of a datum in the 3-sphere**, dual to the boundary of the 4-simplex, has a
ribbonisation, for every datum. -/
theorem exists_isRibbonisation_pointLabel (D : SpecialOrbifoldDatum k θ) :
    ∃ G : DGGPR.CobordismGraph (S := SphereDual.emptySurface (C := C) ∅)
        (S' := SphereDual.emptySurface ∅) (BordismB.sphere 2),
      D.IsRibbonisation (R := SphereDual.emptySurface ∅) (R' := SphereDual.emptySurface ∅)
        SphereModel.bordism (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel SphereModel.bordism)
        (D.pointLabel SphereModel.bordism) G :=
  SphereDual.exists_isRibbonisation_pointLabel D ∅ ∅

open TensorCat TensorCat.Pointed SpecialDatumSanity in
/-- **The number of the 3-sphere.**  For the datum on a line `x` with the twist `q` and the weight
`c` of the sheets, the numbers on the coupons of every ribbonisation multiply to `c ^ 10 / q`: the
three positive tetrahedra give `q⁻³ c⁻⁶`, the two negative ones `q² c⁻⁴` and the ten discs `c ^ 20`.
-/
theorem prod_scalar_sphere {H : Type u} [AddCommGroup H] {K : Type v} [Field K]
    (b : Bicharacter H K) (x : H) (c : Kˣ)
    {G : DGGPR.CobordismGraph (S := SphereDual.emptySurface (C := Pointed b) ∅)
      (S' := SphereDual.emptySurface ∅) (BordismB.sphere 2)}
    (h : (pointedDatum b x c).IsRibbonisation (R := SphereDual.emptySurface ∅)
      (R' := SphereDual.emptySurface ∅) SphereModel.bordism
      (fun _ => ⟨_, (pointedDatum b x c).bimodule⟩)
      ((pointedDatum b x c).discLabel SphereModel.bordism)
      ((pointedDatum b x c).pointLabel SphereModel.bordism) G) :
    ∏ i, scalar (G.diagram.colouring.coupon i) = (c : K) ^ 10 / b.toFun x x := by
  refine (prod_scalar_coupon h).trans ((congrArg₂ (· * ·) (prod_scalar_pointLabel_sphere b x c)
    (prod_scalar_discLabel_sphere b x c)).trans ?_)
  have hc := c.ne_zero
  field_simp

/-- **Any skeleta can be drawn on the discs** of the foam of a datum in the 3-sphere: there is a
ribbonisation that shows the coupons of given networks. -/
theorem exists_isRibbonisation_networks (D : SpecialOrbifoldDatum k θ)
    {N : SphereModel.bordism.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (D.discLabel SphereModel.bordism e) (N e) 1) :
    ∃ G : DGGPR.CobordismGraph (S := SphereDual.emptySurface (C := C) ∅)
        (S' := SphereDual.emptySurface ∅) (BordismB.sphere 2),
      D.IsRibbonisation (R := SphereDual.emptySurface ∅) (R' := SphereDual.emptySurface ∅)
        SphereModel.bordism (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel SphereModel.bordism)
        (D.pointLabel SphereModel.bordism) G ∧
      ∀ e, ∀ v ∈ (N e).figure.2, ∃ w ∈ G.figure.2, w.2 = v.2 := by
  choose f hf using SphereDual.exists_mk_eq_pointLabel D
  have key := exists_isRibbonisation_sphere D (fun _ => ⟨D.T, D.bimodule⟩) hN f
  rwa [funext hf] at key

/-- **The five tetrahedra of the boundary of the 4-simplex** have the labels `α` and `ᾱ` in turn. -/
theorem pointLabel_sphere (D : SpecialOrbifoldDatum k θ) (i : Fin 5) :
    D.pointLabel SphereModel.bordism (TriangulationB.simplexBoundaryB.facet i) =
      ![Arrow.mk D.alpha, Arrow.mk D.alphaBar, Arrow.mk D.alpha, Arrow.mk D.alphaBar,
        Arrow.mk D.alpha] i := by
  have h : SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet i) = (-1) ^ (i : ℕ) :=
    TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 3) i
  show (if SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet i) = 1 then _ else _) = _
  rw [h]
  fin_cases i <;> simp (decide := true)

/-- In the 3-sphere every disc has the point `ψ²`. -/
theorem discLabel_sphere (D : SpecialOrbifoldDatum k θ)
    (e : SphereModel.bordism.toTriangulation.Simplex 1) :
    D.discLabel SphereModel.bordism e = D.psi.hom ≫ D.psi.hom := by
  have h : dualWeight SphereModel.bordism e.1 = 2 := if_neg (by
    rintro (⟨s, hs, -⟩ | ⟨s, hs, -⟩) <;> exact hs.elim)
  rw [discLabel, h]
  exact pow_two (End.of D.psi.hom)

/-- A half-disc, dual to an edge of one of the two ends, has the point `ψ`. -/
theorem discLabel_of_mem_ends {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
    (e : t.toTriangulation.Simplex 1)
    (he : (∃ s ∈ τ.toTriangulation.faces, s.image t.inVertex = e.1) ∨
      ∃ s ∈ τ'.toTriangulation.faces, s.image t.outVertex = e.1) :
    D.discLabel t e = D.psi.hom := by
  rw [discLabel, dualWeight, if_pos he]
  exact pow_one (End.of D.psi.hom)

/-- A whole disc, dual to an edge of neither end, has the point `ψ²`, also if a vertex of the edge
lies in an end. -/
theorem discLabel_of_notMem_ends {X Y : ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
    (e : t.toTriangulation.Simplex 1)
    (he : ¬ ((∃ s ∈ τ.toTriangulation.faces, s.image t.inVertex = e.1) ∨
      ∃ s ∈ τ'.toTriangulation.faces, s.image t.outVertex = e.1)) :
    D.discLabel t e = D.psi.hom ≫ D.psi.hom := by
  rw [discLabel, dualWeight, if_neg he]
  exact pow_two (End.of D.psi.hom)

/-- **The ball**, triangulated as the cone over the boundary of a tetrahedron with the apex `1`: the
half-discs of the six edges of the sphere have the point `ψ`, the discs of the four edges at the
apex have the point `ψ²`. -/
theorem discLabel_ball (B : CGP.UnitBall.Model) (D : SpecialOrbifoldDatum k θ)
    (e : (FurtherTheory.DualBall.triangulation B).toTriangulation.Simplex 1) :
    ((1 : Fin 5) ∈ e.1 → D.discLabel (FurtherTheory.DualBall.triangulation B) e =
      D.psi.hom ≫ D.psi.hom) ∧
    ((1 : Fin 5) ∉ e.1 → D.discLabel (FurtherTheory.DualBall.triangulation B) e = D.psi.hom) := by
  classical
  refine ⟨fun he => ?_, fun he => discLabel_of_mem_ends e (.inr ?_)⟩
  · have h : dualWeight (FurtherTheory.DualBall.triangulation B) e.1 = 2 := if_neg (by
      rintro (⟨s, hs, -⟩ | ⟨s, hs, h⟩)
      · exact hs.elim
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h.ge he)
        exact Fin.succAbove_ne (1 : Fin 5) j hj)
    rw [discLabel, h]
    exact pow_two (End.of D.psi.hom)
  · have h : ∀ v ∈ e.1, ∃ j : Fin 4, (1 : Fin 5).succAbove j = v := fun v hv =>
      Fin.exists_succAbove_eq fun h => he (h ▸ hv)
    let s : Finset (Fin 4) := Finset.univ.filter fun j => (1 : Fin 5).succAbove j ∈ e.1
    have hs : s.image (1 : Fin 5).succAbove = e.1 := by
      ext v
      simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hv⟩ => hv ▸ hj, fun hv => let ⟨j, hj⟩ := h v hv; ⟨j, hj.symm ▸ hv, hj⟩⟩
    have hc : s.card = 2 := (Finset.card_image_of_injective s
      Fin.succAbove_right_injective).symm.trans ((congrArg Finset.card hs).trans e.2.2)
    exact ⟨s, ⟨Finset.card_pos.1 (by rw [hc]; norm_num), fun h => by rw [h] at hc; simp at hc⟩, hs⟩

end DefectTQFT.RibbonisationSanity

end
