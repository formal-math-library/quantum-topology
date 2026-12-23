/-
Charts of the second subdivision about the dual spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineReading
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FourMoveChain
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.LinkChart
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpecialHomeomorph
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineSpecial

/-!
# The dual spine in the subdivided gluing

The barycentres that do not come from vertices of a gluing without reversed edges are spherical,
as subdividing is a chain of moves that adds spherical vertices.  So their links in the
polyhedron of the second subdivision are spheres, and this polyhedron is a manifold without
boundary near the dual spine, which is a special polyhedron.

## Main results

* `TetrahedralGluing.exists_chart_dualSpine`: charts at the points of the dual spine.
* `TetrahedralGluing.isSpecialPolyhedron_dualSpineComplex`: it is special.
-/

open Equiv Finset Geometry Canon Canon.Ends Canon.GluingSpines

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} (g : TetrahedralGluing σ)

/-- In the second subdivision of a gluing of several tetrahedra without reversed edges the
vertices that are not original are spherical. -/
theorem isSphericalVertex_secondSubdivision [Finite σ] [Nontrivial σ] (hg : g.HasNoReversedEdge)
    {v : (secondSubdivision g).EndPair} (hv : (secondSubdivision g).tail v = v)
    (hv' : v ∉ markRoots (secondSubdivision g) originalMarks) :
    (secondSubdivision g).IsSphericalVertex v := by
  have h := (markedEquivalent_secondSubdivision hg).1.rootedEquivalent_of_respectsGluing.2
    fun _ _ _ _ => Iff.rfl
  simp only [MarkedGluing.rooted, markRoots_true] at h
  exact (h.isRooted_iff.1 ⟨‹_›, ‹_›, hg, fun _ hr => hr, fun _ hw hn => absurd hw hn,
    fun c => ⟨_, tail_cornerClass g c, Relation.EqvGen.refl _⟩⟩).spherical v hv hv'

variable [Fintype (secondSubdivision g).Vertices] [DecidableEq (secondSubdivision g).Vertices]

omit [Fintype (secondSubdivision g).Vertices] [DecidableEq (secondSubdivision g).Vertices] in
/-- The vertices of the dual spine are not original. -/
theorem notMem_markRoots_of_mem_dualSpineVertices {v : (secondSubdivision g).Vertices}
    (hv : v ∈ g.dualSpineVertices) :
    v.1 ∉ markRoots (secondSubdivision g) originalMarks := by
  rintro ⟨⟨⟨x, ρ⟩, i⟩, ⟨hi, hρ, -⟩, hc⟩
  simp only at hi hρ
  subst hi
  obtain rfl : v = (secondSubdivision g).cornerVertex ((x, ρ), 0) := Subtype.ext hc.symm
  exact g.cornerVertex_mem_dualSpineVertices_iff.1 hv
    ((by decide +kernel : ∀ ρ : Perm (Fin 4), ρ 0 = 0 → 0 ∈ cellLabels ρ 0) ρ hρ)

section Link

/-- The link of a spherical vertex of a second subdivision has Euler characteristic two. -/
theorem eulerChar_linkTriangles_secondSubdivision [Finite σ]
    [DecidableEq ((secondSubdivision g).Vertices → ℝ)] (v : (secondSubdivision g).Vertices)
    (hsph : (secondSubdivision g).IsSphericalVertex v.1)
    (hdeg : ∀ e ∈ TriangleSurface.edges
      (linkTriangles (SpineModels.finite_faces_realise
        (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex)
        (SpineModels.corner v)),
      TriangleSurface.degree (linkTriangles (SpineModels.finite_faces_realise
        (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex)
        (SpineModels.corner v)) e = 2) :
    TriangleSurface.eulerChar (linkTriangles (SpineModels.finite_faces_realise
      (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex)
      (SpineModels.corner v)) = 2 := by
  classical
  have hL : ∀ f, (subdivision g).vertexMap f = 1 := fun _ => rfl
  set p := SpineModels.corner (ι := (secondSubdivision g).Vertices) v with hp
  set T := linkTriangles (SpineModels.finite_faces_realise
    (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex) p with hT
  let := Fintype.ofFinite σ
  have hcard : ∀ z, ((subdivision g).facetPoints z).card = 4 := fun z => by
    rw [facetPoints, card_image_of_injective _ ((subdivision g).cornerPosition_injective hL z),
      card_univ, Fintype.card_fin]
  have hcorner : ∀ {c}, (secondSubdivision g).cornerClass c = v.1 → (subdivision g).cornerPosition
      c = p :=
    fun {c} hc => congrArg SpineModels.corner (Subtype.ext hc)
  -- the triangles of the link are the corners
  have hF : T.card = Nat.card ((secondSubdivision g).CornerAt v.1) := by
    let f : (secondSubdivision g).CornerAt v.1 → T :=
        fun c => ⟨((subdivision g).facetPoints c.1.1).erase p, by
      refine (mem_linkTriangles _).2 ⟨notMem_erase _ _, ?_, ?_⟩
      · rw [insert_erase (hcorner c.2 ▸ mem_image_of_mem _ (mem_univ c.1.2) :
          p ∈ (subdivision g).facetPoints c.1.1)]
        exact (subdivision g).mem_faces_iff_facetPoints.2
          ⟨⟨_, mem_image_of_mem _ (mem_univ 0)⟩, c.1.1, subset_rfl⟩
      · rw [card_erase_of_mem (hcorner c.2 ▸ mem_image_of_mem _ (mem_univ c.1.2) :
          p ∈ (subdivision g).facetPoints c.1.1), hcard]⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨fun c d h => ?_, fun t => ?_⟩)).symm ▸
      (Nat.card_eq_finsetCard T).symm
    · have hmem : ∀ c : (secondSubdivision g).CornerAt v.1,
        p ∈ (subdivision g).facetPoints c.1.1 := fun c =>
        hcorner c.2 ▸ mem_image_of_mem _ (mem_univ c.1.2)
      have e := congrArg (insert p) (Subtype.ext_iff.1 h)
      simp only [f, insert_erase (hmem c), insert_erase (hmem d)] at e
      have e1 := (subdivision g).facetPoints_injective hL e
      refine Subtype.ext (Prod.ext e1 ((subdivision g).cornerPosition_injective hL c.1.1 ?_))
      show (subdivision g).cornerPosition c.1 = (subdivision g).cornerPosition (c.1.1, d.1.2)
      rw [e1, hcorner c.2, hcorner d.2]
    · obtain ⟨hpt, hf, hc⟩ := (mem_linkTriangles _).1 t.2
      obtain ⟨-, z, hz⟩ := (subdivision g).mem_faces_iff_facetPoints.1 hf
      obtain ⟨i, -, hi⟩ := mem_image.1 (hz (mem_insert_self p t.1))
      refine ⟨⟨(z, i), congrArg Subtype.val (SpineModels.corner_injective hi)⟩, Subtype.ext ?_⟩
      show ((subdivision g).facetPoints z).erase p = t.1
      rw [← eq_of_subset_of_card_le hz (by rw [hcard, card_insert_of_notMem hpt, hc]),
        erase_insert hpt]
  -- its vertices are the edge ends
  have hV : (TriangleSurface.vertices T).card = Nat.card ((secondSubdivision g).EdgeFrom v.1) := by
    have htail : ∀ w, (secondSubdivision g).tail ((secondSubdivision g).tail w) =
        (secondSubdivision g).tail w := fun w => by
      obtain ⟨x, rfl⟩ := (secondSubdivision g).exists_endPair w
      rfl
    have hrep : ∀ e : (secondSubdivision g).EdgeFrom v.1, ∃ z i j,
        i ≠ j ∧ (secondSubdivision g).endPair (z, i, j) = e.1 ∧
        (secondSubdivision g).cornerClass (z, i) = v.1 := by
      rintro ⟨e, he, hne⟩
      obtain ⟨⟨z, i, j⟩, rfl⟩ := (secondSubdivision g).exists_endPair e
      exact ⟨z, i, j, fun h => hne (by subst h; exact he), rfl, he⟩
    let f : (secondSubdivision g).EdgeFrom v.1 → TriangleSurface.vertices T := fun e =>
      ⟨SpineModels.corner ⟨(secondSubdivision g).tail ((secondSubdivision g).reverse e.1),
          htail _⟩, by
        obtain ⟨z, i, j, hij, he, hi⟩ := hrep e
        have hpz : p ∈ (subdivision g).facetPoints z :=
          hcorner hi ▸ mem_image_of_mem _ (mem_univ i)
        have hw : SpineModels.corner (ι :=
            (secondSubdivision g).Vertices) ⟨(secondSubdivision g).tail ((secondSubdivision
                g).reverse e.1), htail _⟩ =
            (subdivision g).cornerPosition (z, j) :=
          congrArg SpineModels.corner (Subtype.ext (by rw [← he]; rfl))
        refine TriangleSurface.mem_vertices.2 ⟨((subdivision g).facetPoints z).erase p,
          (mem_linkTriangles _).2 ⟨notMem_erase _ _, ?_, by rw [card_erase_of_mem hpz, hcard]⟩,
          mem_erase.2 ⟨hw ▸ fun h => hij ((subdivision g).cornerPosition_injective hL z
            (h.trans (hcorner hi).symm)).symm, hw ▸ mem_image_of_mem _ (mem_univ j)⟩⟩
        rw [insert_erase hpz]
        exact (subdivision g).mem_faces_iff_facetPoints.2 ⟨⟨p, hpz⟩, z, subset_rfl⟩⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨fun d e h => ?_, fun w => ?_⟩)).symm ▸
      (Nat.card_eq_finsetCard _).symm
    · obtain ⟨z, i, j, hij, he, hi⟩ := hrep d
      obtain ⟨z', i', j', hij', he', hi'⟩ := hrep e
      have hj : (secondSubdivision g).cornerClass (z, j) = (secondSubdivision g).cornerClass (z',
          j') := by
        have := congrArg Subtype.val (SpineModels.corner_injective (Subtype.ext_iff.1 h))
        rwa [← he, ← he'] at this
      obtain rfl := ((subdivision g).cellLabels_eq hL (hi.trans hi'.symm)).1
      obtain rfl := ((subdivision g).cellLabels_eq hL hj).1
      exact Subtype.ext (he.symm.trans (((subdivision g).endPair_eq_of_cornerClass hL hij
        (hi.trans hi'.symm) hj).trans he'))
    · obtain ⟨t, ht, hwt⟩ := TriangleSurface.mem_vertices.1 w.2
      obtain ⟨hpt, hf, -⟩ := (mem_linkTriangles _).1 ht
      obtain ⟨-, z, hz⟩ := (subdivision g).mem_faces_iff_facetPoints.1 hf
      obtain ⟨i, -, hi⟩ := mem_image.1 (hz (mem_insert_self p t))
      obtain ⟨j, -, hj⟩ := mem_image.1 (hz (mem_insert_of_mem hwt))
      have hi' : (secondSubdivision g).cornerClass (z, i) = v.1 :=
        congrArg Subtype.val (SpineModels.corner_injective hi)
      have hij : i ≠ j := fun h => hpt ((hi.symm.trans (h ▸ hj)) ▸ hwt)
      refine ⟨⟨(secondSubdivision g).endPair (z, i, j), hi', fun h => hij ?_⟩, Subtype.ext ?_⟩
      · exact (isVertexPair_iff_of_eq (secondSubdivision g) (x := (z, i, i)) (y :=
          (z, i, j)) (hi'.trans h.symm)).1 rfl
      · show SpineModels.corner _ = (w : (secondSubdivision g).Vertices → ℝ)
        rw [← hj]
        rfl
  -- two triangles at each edge
  have h3 : ∀ t ∈ T, t.card = 3 := fun t ht => ((mem_linkTriangles _).1 ht).2.2
  have hE : 2 * (TriangleSurface.edges T).card = 3 * T.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := TriangleSurface.edges T) (t := T) (r := fun e t => e ⊆ t)
    have h1 : ∀ e ∈ TriangleSurface.edges T, (T.bipartiteAbove (fun e t => e ⊆ t) e).card = 2 :=
      hdeg
    have h2 : ∀ t ∈ T, ((TriangleSurface.edges T).bipartiteBelow (fun e t => e ⊆ t) t).card = 3 :=
      fun t ht => by
        rw [show (TriangleSurface.edges T).bipartiteBelow (fun e t => e ⊆ t) t =
            t.powersetCard 2 from Finset.ext fun e => by
          simp only [mem_bipartiteBelow, TriangleSurface.mem_edges, mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩⟩]
        rw [card_powersetCard, h3 t ht]
        rfl
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at this
    omega
  have hs : 2 * Nat.card ((secondSubdivision g).EdgeFrom v.1) = Nat.card ((secondSubdivision
      g).CornerAt v.1) + 4 := hsph
  rw [← hV, ← hF] at hs
  simp only [TriangleSurface.eulerChar]
  omega

end Link

/-- **Charts about the dual spine.**  In the second subdivision of a gluing of several tetrahedra
without reversed edges each point of the dual spine has a chart and is off the boundary. -/
theorem exists_chart_dualSpine [Finite σ] [Nontrivial σ] (hg : g.HasNoReversedEdge)
    {x : (secondSubdivision g).Vertices → ℝ} (hx : x ∈ g.dualSpineComplex.space) :
    (∃ U f, IsPLChartOn 3 (SpineModels.realise
      (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex).space U f ∧ x ∈ U) ∧
      x ∉ plBoundary 3 (SpineModels.realise
        (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex).space := by
  classical
  let : LinearOrder ((secondSubdivision g).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  let _ : DecidableEq ((secondSubdivision g).Vertices → ℝ) := LinearOrder.toDecidableEq
  let := Fintype.ofFinite σ
  set X := SpineModels.realise
    (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex
  have hXfin : X.faces.Finite := SpineModels.finite_faces_realise _
  have hpm := (subdivision g).isTetrahedralPseudomanifold_realise fun _ => rfl
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace g.dualSpineComplex hx
  have hsX : s ∈ X.faces := g.faces_dualSpineComplex_subset hs
  obtain ⟨a, ha, has⟩ := SpineModels.mem_faces_realise_iff.1 hs
  obtain ⟨w, hw⟩ := (g.dualSpine.isRelLowerSet_faces ha).1
  set p := SpineModels.corner w with hp
  have hps : p ∈ s := by
    rw [← has]
    convert mem_image_of_mem SpineModels.corner hw
  have hpX : {p} ∈ X.faces :=
    X.down_closed hsX (singleton_subset_iff.2 hps) (singleton_nonempty p)
  obtain ⟨hS, hC, hB⟩ := hpm.isSurface_link hpX
  have hdeg : ∀ e ∈ TriangleSurface.edges (linkTriangles hXfin p),
      TriangleSurface.degree (linkTriangles hXfin p) e = 2 := fun e he => by
    have h1 := hS.degree_le e he
    have h2 : TriangleSurface.degree (linkTriangles hXfin p) e ≠ 1 := fun h =>
      (Finset.ext_iff.1 hB e).1 (mem_filter.2 ⟨he, h⟩) |> notMem_empty e
    have h3 := TriangleSurface.one_le_degree he
    omega
  have hsph := g.isSphericalVertex_secondSubdivision hg w.2
    (g.notMem_markRoots_of_mem_dualSpineVertices (ha.2 (mem_coe.2 hw)))
  have hχ := g.eulerChar_linkTriangles_secondSubdivision w hsph hdeg
  have hfaces : ∀ q ∈ linkTriangles hXfin p, q ∈ X.faces := fun q hq => by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hXfin).1 hq
    exact X.down_closed h2 (subset_insert p q) (card_pos.1 (by omega))
  obtain ⟨q, hq⟩ := hC.1
  obtain ⟨y, hy⟩ := X.nonempty_of_mem_faces (hfaces q hq)
  obtain ⟨φ, hφ⟩ := exists_bijOn_gaugeSphere hS hC hB hχ hfaces
  obtain ⟨U, f, hf, hU⟩ := exists_isPLChartOn_star hXfin (fun t ht => hpm.exists_topFace ht)
    (v := p) (φ := φ) (P := fun _ => True) (Pi.single 0 2) trivial (fun _ _ _ => Iff.rfl)
    (fun y hy => iff_of_true trivial (by
      have h1 := norm_nonneg ![y 1, y 2]
      have h2 := neg_abs_le (y 0)
      rw [squareGauge] at hy
      simp
      linarith))
    (by simpa using hφ) ⟨y, Set.mem_biUnion hq (subset_convexHull ℝ _ hy)⟩
  have hxU : x ∈ U := hU _ hsX hps hxs
  refine ⟨⟨U, f, hf, hxU⟩, fun hbd => ?_⟩
  obtain ⟨u, huc, -, hdu⟩ := (mem_plBoundary_iff_isBoundaryFace hXfin hf hsX hxs hxU).1 hbd
  rw [TriangleSurface.degree] at hdu
  obtain ⟨Q, hQ⟩ := card_pos.1 (by omega : 0 < ((topFaces hXfin 3).filter (u ⊆ ·)).card)
  obtain ⟨hQ, huQ⟩ := mem_filter.1 hQ
  have := hpm.card_topFaces (X.down_closed ((mem_topFaces hXfin).1 hQ).1 huQ
    (card_pos.1 (by omega))) huc
  exact absurd (hdu.symm.trans (by convert this)) (by decide : ¬(1 : ℕ) = 2)

/-- The dual spine of a gluing is a special polyhedron. -/
theorem isSpecialPolyhedron_dualSpineComplex [Finite σ] [Nonempty σ] :
    IsSpecialPolyhedron g.dualSpineComplex.space := by
  have := g.compactSpace_spineSet
  have h := g.isSpineRealisation_secondWeights
  have hc : Continuous fun x : g.spineSet => (⟨g.secondWeights x,
      h.image_eq.subset (Set.mem_image_of_mem _ x.2)⟩ : g.dualSpineComplex.space) :=
    (g.continuous_secondWeights.comp continuous_subtype_val).subtype_mk _
  let θ := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨fun x y e => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val e)),
      fun z => let ⟨x, hx, hxz⟩ := h.image_eq.superset z.2; ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩)
  exact SpinePointKinds.isSpecialPolyhedron_of_homeomorph θ.symm g.isSpecialPolyhedron_spineSet

end TetrahedralGluing

end
