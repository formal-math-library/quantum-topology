/-
The boundary triangles and the planes of a polyhedron that fills a covering.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Faces
import Canon.Bridge.Proofs.TorusTheorem.Homology.SimplicialPotential
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Cover

/-!
# Boundary triangles and planes

A lifted triangle is on one lifted tetrahedron when it is over the boundary of the polyhedron and
on two otherwise; every point over the boundary has its carrier in such a triangle, and the
components over the boundary are path components.

## Main results

* `TorusTheorem.exists_cofaces`: the tetrahedra at a triangle.
* `TorusTheorem.exists_boundaryCell`: the carrier of a point over the outside.
* `TorusTheorem.joinedIn_of_mem_component`: the components over the outside.
* `TorusTheorem.pieceAt_eq_of_mem_component`: their pieces.
* `TorusTheorem.isManifoldVertex_coord`: vertices below are manifold vertices.
-/

open Set Topology Geometry Filter
open Canon (openFace openFace_singleton openFace_subset_convexHull openFace_subset_space
  plBoundary topFaces mem_topFaces)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron IsSimplexLift liftedFaces outside)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

variable (h : IsCoveredPolyhedron p K K ρ coord)

include h

/-- What is outside is the image of the boundary of the polyhedron, where there is polyhedron. -/
theorem mem_outside_iff {y : E} (hy : y ∈ K.space) :
    ρ y ∈ outside K ρ ↔ y ∈ plBoundary 3 K.space := by
  rw [outside, mem_compl_iff]
  refine ⟨fun hh => by_contra fun hb => hh (mem_image_of_mem ρ ⟨hy, hb⟩), fun hb => ?_⟩
  rintro ⟨x, hx, e⟩
  exact hx.2 (h.injOn hx.1 hy e ▸ hb)

variable [FiniteDimensional ℝ E]

/-- The lifted tetrahedra at a lifted triangle: one if it is over the boundary, when all its
vertices are outside, and two otherwise. -/
theorem exists_cofaces (t : LiftedCell p K ρ 2) :
    (∃ q : LiftedCell p K ρ 3, (∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q) ∧
      ∀ v ∈ t.1, p v ∈ outside K ρ) ∨
    ∃ q q' : LiftedCell p K ρ 3, q ≠ q' ∧ ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q ∨ x = q' := by
  obtain ⟨s, hs, σ, hσ, hts⟩ := t.2.1
  have himg : t.1.image (coord ∘ p) = s := by rw [hts]; exact h.image_coord (h.subset hs) hσ
  have hsc : s.card = 3 := by
    rw [← himg, Finset.card_image_of_injOn (h.injOn_coord t.2.1), t.2.2]
  obtain ⟨y, hy⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces hs)
  obtain ⟨U, f, hf, hyU⟩ := h.manifold y (openFace_subset_space hs hy)
  obtain ⟨h₁, h₂, hiff⟩ := Canon.card_filter_topFaces h.finite_K hf hs hsc hy hyU
  have hup : ∀ b ∈ (topFaces h.finite_K 3).filter (s ⊆ ·),
      ∃ q : LiftedCell p K ρ 3, t.1 ⊆ q.1 ∧ q.1.image (coord ∘ p) = b := by
    intro b hb
    obtain ⟨hb, hsb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hbK, hbc⟩ := (mem_topFaces h.finite_K).1 hb
    obtain ⟨q, hq, htq, hqb⟩ := (h.exists_unique_above t.2.1 hbK (himg ▸ hsb)).exists
    exact ⟨⟨q, hq, by rw [← Finset.card_image_of_injOn (h.injOn_coord hq), hqb, hbc]⟩, htq, hqb⟩
  have hdown : ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 →
      x.1.image (coord ∘ p) ∈ (topFaces h.finite_K 3).filter (s ⊆ ·) := fun x hx =>
    Finset.mem_filter.2 ⟨(mem_topFaces h.finite_K).2 ⟨h.image_coord_mem x.2.1, by
      rw [Finset.card_image_of_injOn (h.injOn_coord x.2.1), x.2.2]⟩,
      himg ▸ Finset.image_subset_image hx⟩
  have hinj : ∀ x x' : LiftedCell p K ρ 3, t.1 ⊆ x.1 → t.1 ⊆ x'.1 →
      x.1.image (coord ∘ p) = x'.1.image (coord ∘ p) → x = x' := fun x x' hx hx' e =>
    Subtype.ext ((h.exists_unique_above t.2.1 (h.image_coord_mem x'.2.1)
      (Finset.image_subset_image hx')).unique ⟨x.2.1, hx, e⟩ ⟨x'.2.1, hx', rfl⟩)
  rcases (show ((topFaces h.finite_K 3).filter (s ⊆ ·)).card = 1 ∨
      ((topFaces h.finite_K 3).filter (s ⊆ ·)).card = 2 by omega) with hc | hc
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
    obtain ⟨q, htq, hqb⟩ := hup b (hb ▸ Finset.mem_singleton_self b)
    refine Or.inl ⟨q, fun x => ⟨fun hx => hinj x q hx htq ?_, fun e => e ▸ htq⟩, fun v hv => ?_⟩
    · rw [hqb]
      exact Finset.mem_singleton.1 (hb ▸ hdown x hx)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hts ▸ hv)
      have hy' := openFace_subset_convexHull s hy
      have hyo : p (σ y) ∈ outside K ρ := by
        rw [hσ.2 y hy', mem_outside_iff h (openFace_subset_space hs hy)]
        exact hiff.1 hc
      exact connectedComponentIn_subset (p ⁻¹' outside K ρ) _
        (h.vertex_mem_component hs hσ hy hyo hu)
  · obtain ⟨b, b', hne, hb⟩ := Finset.card_eq_two.1 hc
    obtain ⟨q, htq, hqb⟩ := hup b (hb ▸ Finset.mem_insert_self b _)
    obtain ⟨q', htq', hqb'⟩ := hup b' (hb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
    refine Or.inr ⟨q, q', fun e => hne (hqb.symm.trans (e ▸ hqb')), fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have hx' := hdown x hx
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hx'
      exact hx'.imp (fun e => hinj x q hx htq (e.trans hqb.symm))
        fun e => hinj x q' hx htq' (e.trans hqb'.symm)
    · rintro (rfl | rfl) <;> assumption

/-- The carrier of a point over the outside lies in a lifted triangle that is on one lifted
tetrahedron only. -/
theorem exists_boundaryCell (hfull : ρ '' K.space = univ) {z : T} (hz : p z ∈ outside K ρ) :
    ∃ t : LiftedCell p K ρ 2, carrier p K ρ z ⊆ t.1 ∧
      ∃ q : LiftedCell p K ρ 3, ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through (z := z) (hfull ▸ mem_univ (p z))
  rw [hσ.2 y (openFace_subset_convexHull s hy),
    mem_outside_iff h (openFace_subset_space hs hy)] at hz
  obtain ⟨u, hu, hsu⟩ := Canon.exists_boundaryTriangle_superset h.finite_K h.manifold hs hy hz
  obtain ⟨huK, huc, -⟩ := (Canon.mem_boundaryTriangles_topFaces h.finite_K).1 hu
  obtain ⟨b, hb, hsb, hbu⟩ := (h.exists_unique_above ⟨s, hs, σ, hσ, rfl⟩ huK
    (show (s.image σ).image (coord ∘ p) ⊆ u by rwa [h.image_coord (h.subset hs) hσ])).exists
  refine ⟨⟨b, hb, by rw [← Finset.card_image_of_injOn (h.injOn_coord hb), hbu, huc]⟩,
    by rwa [carrier_eq h hs hσ hy], ?_⟩
  rcases exists_cofaces h ⟨b, hb, by rw [← Finset.card_image_of_injOn (h.injOn_coord hb), hbu,
    huc]⟩ with ⟨q, hq, -⟩ | ⟨q, q', hne, hq⟩
  · exact ⟨q, hq⟩
  · exfalso
    have hd := (Canon.TriangleSurface.mem_boundaryTriangles.1 hu).2
    obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.1 hd
    have himg : ∀ x : LiftedCell p K ρ 3, b ⊆ x.1 → x.1.image (coord ∘ p) = b₁ := fun x hx => by
      refine Finset.mem_singleton.1 (hb₁ ▸ Finset.mem_filter.2 ⟨(mem_topFaces h.finite_K).2
        ⟨h.image_coord_mem x.2.1, ?_⟩, hbu ▸ Finset.image_subset_image hx⟩)
      rw [Finset.card_image_of_injOn (h.injOn_coord x.2.1), x.2.2]
    have hq₁ := (hq q).2 (Or.inl rfl)
    have hq₂ := (hq q').2 (Or.inr rfl)
    exact hne (Subtype.ext ((h.exists_unique_above hb (h.image_coord_mem q'.2.1)
      (Finset.image_subset_image hq₂)).unique
      ⟨q.2.1, hq₁, (himg q hq₁).trans (himg q' hq₂).symm⟩ ⟨q'.2.1, hq₂, rfl⟩))

omit [FiniteDimensional ℝ E] in
/-- A point over the outside is joined there to the vertices of its carrier. -/
theorem joinedIn_carrier (hfull : ρ '' K.space = univ) {z v : T} (hz : p z ∈ outside K ρ)
    (hv : v ∈ carrier p K ρ z) : JoinedIn (p ⁻¹' outside K ρ) v z := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through (z := z) (hfull ▸ mem_univ (p z))
  rw [carrier_eq h hs hσ hy] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  have hy' := openFace_subset_convexHull s hy
  rw [hσ.2 y hy'] at hz
  obtain ⟨t, ht, hyt, hto⟩ := h.exists_outer_face y (K.convexHull_subset_space hs hy') hz
  have hst := Canon.face_subset_of_mem hs ht hy hyt
  have hs' : MapsTo σ (convexHull ℝ (s : Set E)) (p ⁻¹' outside K ρ) := fun c hc => by
    rw [mem_preimage, hσ.2 c hc]
    exact hto (mem_image_of_mem ρ (convexHull_mono (Finset.coe_subset.2 hst) hc))
  exact ((convex_convexHull ℝ (s : Set E)).isPathConnected
    ⟨y, hy'⟩).image' hσ.1 |>.joinedIn _ (mem_image_of_mem σ (subset_convexHull ℝ _ hu)) _
      (mem_image_of_mem σ hy') |>.mono hs'.image_subset

omit [FiniteDimensional ℝ E] in
/-- The components over the outside are path connected. -/
theorem joinedIn_of_mem_component (hfull : ρ '' K.space = univ) {v z : T}
    (hv : p v ∈ outside K ρ) (hz : z ∈ connectedComponentIn (p ⁻¹' outside K ρ) v) :
    JoinedIn (p ⁻¹' outside K ρ) v z := by
  set S := p ⁻¹' outside K ρ
  set C := connectedComponentIn S v
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have := Subtype.preconnectedSpace (isPreconnected_connectedComponentIn : IsPreconnected C)
  have hl : IsLocallyConstant fun w : C => JoinedIn S v w.1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (eventually_carrier_subset h hfull w.1)] with w' hw'
    obtain ⟨u, hu⟩ := carrier_nonempty h hfull w.1
    have hj := ((joinedIn_carrier h hfull (hCS w.2) hu).symm.trans
      (joinedIn_carrier h hfull (hCS w'.2) (hw' hu)))
    exact propext ⟨fun hh => hh.trans hj.symm, fun hh => hh.trans hj⟩
  have := hl.apply_eq_of_preconnectedSpace ⟨v, mem_connectedComponentIn hv⟩ ⟨z, hz⟩
  exact cast this (JoinedIn.refl hv)

omit [FiniteDimensional ℝ E] in
/-- Points of one component over the outside have one piece. -/
theorem pieceAt_eq_of_mem_component (hfull : ρ '' K.space = univ) (hp : Canon.IsUniversalCover p)
    (w₀ : T) {A : Set M} (hA : outside K ρ = A) {v z : T} (hv : p v ∈ A) (hz : p z ∈ A)
    (hc : z ∈ connectedComponentIn (p ⁻¹' outside K ρ) v) :
    hp.pieceAt w₀ A v hv = hp.pieceAt w₀ A z hz := by
  subst hA
  exact (hp.pieceAt_eq_iff w₀ hv hz).2 (joinedIn_of_mem_component h hfull hv hc)

/-- Every point of the polyhedron below has a neighbourhood of a 3-manifold. -/
theorem isManifoldVertex_coord (hfull : ρ '' K.space = univ) [T2Space M]
    (y : E) : Canon.IsManifoldVertex h.finite_K y := by
  have hKc : IsCompact K.space := by
    rw [show K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set E) from rfl]
    exact h.finite_K.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace M := isCompact_univ_iff.1 (hfull ▸ h.isCompact_image_space)
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let e : K.space ≃ M := Equiv.ofBijective (fun x => ρ x.1)
    ⟨fun a b hab => Subtype.ext (h.injOn a.2 b.2 hab), fun m => by
      obtain ⟨x, hx, rfl⟩ := hfull ▸ mem_univ m
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  let e' : K.space ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuousOn_iff_continuous_domRestrict.1 h.isPLMapOn.1)
  exact Canon.isManifoldVertex_of_manifold h.finite_K
    (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace.of_homeomorph e'.symm)

end TorusTheorem
