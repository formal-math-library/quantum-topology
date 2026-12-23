/-
Special polyhedra whose complement is a collar of the boundary are special spines.
-/
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.GreatestCoordinate
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.InteriorUnique
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralModel
import Canon.Topology.PiecewiseLinear.Spine.Proofs

/-!
# Spines by their collars

A 3-manifold collapses onto its spines, so the complement of a spine is a half-open collar of the
boundary.  For special polyhedra with several vertices the collar suffices.  Such a polyhedron is
the dual spine of a gluing of tetrahedra, which without its vertices is the interior of the
manifold.  A compact 3-manifold is known by its interior, so the manifold is the gluing without
neighbourhoods of its vertices, and collapses onto the dual spine.

## Main results

* `Canon.GluingSpines.exists_collapse_of_isSpineRelBoundary`: the collapse.
* `Canon.GluingSpines.isSpecialSpine_iff_collar`: special spines by collars.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **Levels near some vertices.**  If a linear function is one at some vertices and less at the
others, the part of a finite complex below a level near one is the closed complement of a derived
neighbourhood of these vertices. -/
theorem exists_derivedNhd_eq_sublevel {X : SimplicialComplex ℝ E} (hX : X.faces.Finite)
    {V : Set E} (l : E →ₗ[ℝ] ℝ) (hone : ∀ v ∈ V, l v = 1)
    (hlt : ∀ v, {v} ∈ X.faces → v ∉ V → l v < 1) :
    ∃ t₀ < (1 : ℝ), ∀ t, t₀ < t → t < 1 → ∃ c, IsCentreMap X c ∧
      HandleCalculus.derivedNhd X c Vᶜ = {x ∈ X.space | l x ≤ t} := by
  obtain ⟨c, hc⟩ := exists_isCentreMap X
  have hfin : {v : E | {v} ∈ X.faces ∧ v ∉ V}.Finite :=
    (hX.preimage Finset.singleton_injective.injOn).subset fun v hv => hv.1
  obtain ⟨t₀, ht₀, ht⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <| hfin.eventually_all.2 fun v hv =>
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (hlt v hv.1 hv.2)) fun t ht => ht.1
  refine ⟨t₀, ht₀, fun t h0 h1 => ?_⟩
  have hV : ∀ v, {v} ∈ X.faces → (v ∈ Vᶜ ↔ v ∈ {v | -t < -l v}) := fun v hv => by
    by_cases h : v ∈ V
    · simp [h, hone v h, h1.le]
    · simpa [h] using ht ⟨h0, h1⟩ v ⟨hv, h⟩
  have hne : ∀ v, {v} ∈ X.faces → -l v ≠ -t := fun v hv h => by
    by_cases hvV : v ∈ V
    · rw [hone v hvV, neg_inj] at h
      exact h1.ne' h
    · exact (ht ⟨h0, h1⟩ v ⟨hv, hvV⟩).ne (neg_inj.1 h)
  obtain ⟨d, hd, hlev, -⟩ := HandleCalculus.exists_levelCentres hc (fun v => -l v) (-t)
  refine ⟨d, hd, ?_⟩
  rw [HandleCalculus.derivedNhd_congr hV, HandleCalculus.derivedNhd_eq_superlevel hd hne hlev]
  refine Set.ext fun x => and_congr_right fun hx => ?_
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  rw [vertexMap_eq_affine hs hxs (P := fun v => -l v)
    (g := -l.toContinuousLinearMap.toContinuousAffineMap) fun v _ => rfl]
  exact neg_le_neg_iff

/-- A manifold with boundary is a frame in itself. -/
theorem isSpineFrame_self {N : SimplicialComplex ℝ E}
    (hN : N.IsCombinatorialManifoldWithBoundary 3) (hb : (N.boundary 3).space.Nonempty) :
    IsSpineFrame N N.space (N.boundary 3).space := by
  have hcpt : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → IsCompact K.space := fun K hK =>
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcb := hcpt (N.boundary 3) (hN.1.subset fun _ hs => hs.1)
  have hT := isTopologicalManifoldWithBoundary_of_links hN
  refine ⟨hcpt N hN.1, subset_rfl, ⟨hcb, space_boundary_subset⟩, ?_, fun x hx => hx.2, hb,
    fun x => (mem_manifoldBoundary_iff_mem_space_boundary hN.1 hT x).symm,
    manifoldInterior_space_boundary hN.1 hT⟩
  rw [preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
  exact (hcb.isClosed.preimage continuous_subtype_val).isOpen_compl

/-- **Collars give collapses.**  A 3-manifold collapses onto a copy of a special polyhedron with
several vertices in its interior if the complement of this polyhedron is a collar of the
boundary. -/
theorem exists_collapse_of_isSpineRelBoundary {N Q : SimplicialComplex ℝ E}
    (hN : N.IsCombinatorialManifoldWithBoundary 3) (hb : (N.boundary 3).space.Nonempty)
    (hQf : Q.faces.Finite) (hQ : IsSpineRelBoundary N.space (N.boundary 3).space Q.space)
    (hspec : IsSpecialPolyhedron Q.space) (htwo : (spineVertices Q.space).Nontrivial) :
    ∃ R : SimplicialComplex ℝ E, R.space ⊆ N.space \ (N.boundary 3).space ∧
      PolyhedronCollapses N.space R.space ∧ Nonempty (PLEquiv Q R) := by
  classical
  -- the polyhedron is the dual spine of a gluing
  obtain ⟨n, hn, K, -, hKN⟩ := exists_gluing_neighbourhood hN hQf hQ.2.1 hspec htwo
  have := Fin.nontrivial_iff_two_le.2 hn
  let := Fintype.ofFinite K.secondSubdivision.Vertices
  let : LinearOrder (K.secondSubdivision.Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  obtain ⟨f, U, hU, hUX, hUD, hf, hfi, hfM, hfQ, hfU⟩ := hKN
  set X := SpineModels.realise K.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex
  have hUr : U ∩ range K.secondWeights = U := by rw [K.range_secondWeights, inter_eq_left.2 hUX]
  have hDU : K.dualSpineComplex.space ⊆ U := fun z hz => mem_of_mem_nhdsWithin
    ((K.mem_space_dualSpineComplex_iff).1 hz).1 (hUD z hz)
  -- the gluing without its vertices is the interior of the manifold
  have hF := isSpineFrame_self hN hb
  obtain ⟨G, -⟩ := (isThickening_secondWeights (K := K) hU (K.range_secondWeights ▸ hUD) hf.1 hfi
    (hUr.symm ▸ hfM) hfQ (hUr.symm ▸ hfU)).exists_homeomorph hF hQ
  obtain ⟨_⟩ := hF.nonempty_chartedSpace hN
  let := G.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  -- so the manifold is the gluing without neighbourhoods of its vertices
  have hV := (K.originalVertices.toFinite.image SpineModels.corner).coe_toFinset
  obtain ⟨a⟩ := TetrahedralGluing.exists_homeomorph_offVertices hV
  obtain ⟨l, hl⟩ := FurtherNotions.ToManifold.exists_linearMap_secondWeights K
  have hone : ∀ v ∈ SpineModels.corner '' K.originalVertices, l v = 1 := fun v hv => by
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := K.image_secondWeights_vertices.superset hv
    rw [hl, K.rootHeight_vertex univ c, if_pos (mem_univ _)]
  have hlt : ∀ x ∈ X.space, x ∉ SpineModels.corner '' K.originalVertices → l x < 1 :=
    fun x hx hxV => by
      obtain ⟨z, rfl⟩ := K.range_secondWeights.superset hx
      rw [hl, K.rootHeight_lt_one_iff]
      exact fun c _ hz => hxV (K.image_secondWeights_vertices.subset
        (mem_image_of_mem _ ⟨c, hz.symm⟩))
  have hT := isTopologicalManifoldWithBoundary_of_links hN
  have hbd : ∀ x : N.space, x ∈ TopManifold.boundary 3 N.space ↔ x.1 ∈ (N.boundary 3).space :=
    fun x => by
      rw [TopManifold.boundary_eq_other_of_other hT,
        mem_manifoldBoundary_iff_mem_space_boundary hN.1 hT]
  let i : ↥(N.space \ (N.boundary 3).space) ≃ₜ ↥(TopManifold.boundary 3 N.space)ᶜ :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 ((hbd _).1 h)⟩
      invFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 ((hbd _).2 h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : CompactSpace N.space := isCompact_iff_compactSpace.1 hF.isCompact
  obtain ⟨t₁, ht₁, h₁⟩ := FurtherNotions.ToManifold.exists_homeomorph_level (.ofOther hT)
    (TetrahedralGluing.hasConeStars_secondSubdivision K hV) l
    (fun v hv => hone v (hV.subset (Finset.mem_coe.2 hv)))
    (fun x hx hxV => hlt x hx fun h => hxV (Finset.mem_coe.1 (hV.superset h)))
    (a.trans (G.trans i))
  obtain ⟨t₂, ht₂, h₂⟩ := exists_derivedNhd_eq_sublevel (X := X)
    (SpineModels.finite_faces_realise _) l hone fun v hv =>
      hlt v (X.convexHull_subset_space hv (by simp))
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt ht₁ ht₂)
  obtain ⟨e⟩ := h₁ t ((le_max_left _ _).trans_lt ht) ht1
  obtain ⟨c, hc, hct⟩ := h₂ t ((le_max_right _ _).trans_lt ht) ht1
  obtain ⟨W, hW, hWs, hKW⟩ := K.exists_truncated hc
  have hcol := hWs ▸ K.polyhedronCollapses_truncated hc
  obtain ⟨k, k', hk, hk', hinv⟩ :=
    Manifold3.Hyperbolisation.exists_piecewiseAffine_bijOn_polyhedra ⟨W, hW.1, rfl⟩ ⟨N, hN.1, rfl⟩
      (.ofOther (isTopologicalManifoldWithBoundary_of_links hW))
      ((Homeomorph.setCongr (hWs.trans hct)).trans e)
  -- it collapses onto the image of the dual spine
  replace hcol := HandleCalculus.polyhedronCollapses_image (X := W.space) (f := k)
    ⟨hk.bijOn.injOn, W, rfl, TetrahedralGluing.isPLMap_of_isPiecewiseAffineOn hW.1
      hk.isPiecewiseAffineOn fun _ => rfl⟩ subset_rfl hcol
  rw [hk.bijOn.image_eq] at hcol
  obtain ⟨R, hR, hRs⟩ := HandleCalculus.exists_triangulation_of_polyhedronCollapses hcol
  have hDW : K.dualSpineComplex.space ⊆ W.space := fun x hx => (hKW hx).1
  obtain ⟨i₁⟩ := HandleCalculus.nonempty_plEquiv_of_bijOn (SpineModels.finite_faces_realise _) hQf
    (f := f) ⟨hf.mono hDU, hfQ ▸ (hfi.mono hDU).bijOn_image⟩
  have hkR : IsPiecewiseAffineBijOn k K.dualSpineComplex.space R.space :=
    hRs ▸ ⟨hk.isPiecewiseAffineOn.mono hDW, (hk.bijOn.injOn.mono hDW).bijOn_image⟩
  obtain ⟨i₂⟩ := HandleCalculus.nonempty_plEquiv_of_bijOn (SpineModels.finite_faces_realise _) hR
    hkR
  refine ⟨R, hRs ▸ ?_, hRs ▸ hcol, ⟨i₁.symm.trans i₂⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hk.bijOn.mapsTo (hDW hx), fun h => (hKW hx).2 ?_⟩
  rw [← plBoundary_eq_space_boundary hN.1 (isPLManifoldSet_of_links hN)] at h
  rw [← plBoundary_eq_space_boundary hW.1 (isPLManifoldSet_of_links hW)]
  exact hinv.1 (hDW hx) ▸ HandleCalculus.image_mem_plBoundary ⟨N, hN.1, rfl⟩ hk' h

/-- **Special spines by collars.**  A special polyhedron with several vertices is a special spine of
a manifold with boundary exactly when it has a copy in the interior whose complement is a collar of
the boundary.  From a closed manifold an open ball is removed first. -/
theorem isSpecialSpine_iff_collar {M : SimplicialComplex ℝ E}
    (hM : M.IsCombinatorialManifoldWithBoundary 3) (hc : IsConnected M.space) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : SimplicialComplex ℝ F}
    (hP : IsSpecialPolyhedron P.space) (htwo : (spineVertices P.space).Nontrivial) :
    IsSpecialSpine M P ↔ ∃ Q : SimplicialComplex ℝ E, Nonempty (PLEquiv P Q) ∧
      ((M.boundary 3).space.Nonempty ∧
          IsSpineRelBoundary M.space (M.boundary 3).space Q.space ∨
        (M.boundary 3).space = ∅ ∧ ∃ N B : SimplicialComplex ℝ E, B.IsCombinatorialBall 3 ∧
          B.space ⊆ M.space ∧ N.IsCombinatorialManifoldWithBoundary 3 ∧
            N.space = M.space \ (B.space \ (B.boundary 3).space) ∧
              IsSpineRelBoundary N.space (N.boundary 3).space Q.space) := by
  constructor
  · rintro ⟨-, Q, ⟨-, -, ⟨hne, hQ, hcol⟩ | ⟨he, N, B, hB, hBM, hN, hNM, -, hQ, hcol⟩⟩, e⟩
    · exact ⟨Q, e, .inl ⟨hne, isSpineRelBoundary_of_collapses hM hQ hcol⟩⟩
    · replace hN : N.IsCombinatorialManifoldWithBoundary 3 := by convert hN
      exact ⟨Q, e, .inr ⟨he, N, B, hB, hBM, hN, hNM, isSpineRelBoundary_of_collapses hN hQ hcol⟩⟩
  · rintro ⟨Q, ⟨e⟩, h⟩
    let θ : P.space ≃ₜ Q.space :=
      { e.toEquiv with
        continuous_toFun := e.isPLMap_toFun.continuous.subtype_mk _
        continuous_invFun := e.isPLMap_invFun.continuous.subtype_mk _ }
    have hspec := SpinePointKinds.isSpecialPolyhedron_of_homeomorph θ.symm hP
    have hQ2 := Matveev.spineVertices_nontrivial_of_plEquiv e htwo
    rcases h with ⟨hne, hQ⟩ | ⟨he, N, B, hB, hBM, hN, hNM, hQ⟩
    · obtain ⟨R, hR, hcol, ⟨e'⟩⟩ :=
        exists_collapse_of_isSpineRelBoundary hM hne e.isPLMap_invFun.1 hQ hspec hQ2
      exact ⟨hP, R, ⟨by convert hM, hc, .inl ⟨hne, hR, hcol⟩⟩, ⟨e.trans e'⟩⟩
    · have hF := isSpineFrame_ball hM he hB hBM
      rw [← hNM] at hF
      obtain ⟨x, hx⟩ := hF.nonempty_boundary
      have hne : (N.boundary 3).space.Nonempty :=
        ⟨x, (mem_manifoldBoundary_iff_mem_space_boundary hN.1
          (isTopologicalManifoldWithBoundary_of_links hN) ⟨x, hF.boundary_subset.2 hx⟩).1
            ((hF.mem_boundary_iff _).1 hx)⟩
      obtain ⟨R, hR, hcol, ⟨e'⟩⟩ :=
        exists_collapse_of_isSpineRelBoundary hN hne e.isPLMap_invFun.1 hQ hspec hQ2
      exact ⟨hP, R, ⟨by convert hM, hc, .inr ⟨he, N, B, hB, hBM, by convert hN, hNM, hne, hR,
        hcol⟩⟩, ⟨e.trans e'⟩⟩

end Canon.GluingSpines

end
