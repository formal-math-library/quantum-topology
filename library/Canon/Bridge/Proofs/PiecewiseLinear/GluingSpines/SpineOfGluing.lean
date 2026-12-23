/-
Gluings of a thickened spine's punctured space have dual spines which are special spines.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CollapseUnique
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineCharts
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FrameOfSpine
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.NeighbourhoodCollapse
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineChain
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TruncatedComplex
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.Topology.TetrahedralGluing.SpineCollapse

/-!
# The dual spine of a homeomorphic gluing is a special spine

A gluing without neighbourhoods of its vertices is a three-manifold that collapses onto the dual
spine.  When the dual spine is a spine of a manifold, this truncated gluing is the frame of the
spine, as a special polyhedron has one thickening that collapses onto it.  Another gluing with the
same punctured space has the same truncation, so the manifold collapses onto its dual spine too.

## Main results

* `TetrahedralGluing.polyhedronCollapses_truncated`: the collapse of the truncated gluing.
* `TetrahedralGluing.exists_isSpecialSpine_of_homeomorph`: the special spine.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

/-- Cone points are a full subcomplex, as no edge joins two of them. -/
theorem Canon.Ends.HasConeStars.fullSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LinearOrder E] {X : SimplicialComplex ℝ E} {V : Finset E} (h : HasConeStars X V) :
    fullSet X V = V := by
  refine subset_antisymm (iUnion₂_subset fun s hs => ?_) fun v hv => mem_iUnion₂.2
    ⟨{v}, ⟨h.vertex_mem v hv, by simpa using hv⟩, subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨v, hv⟩ := X.nonempty_of_mem_faces hs.1
  obtain rfl : s = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => by_contra fun hwv =>
    h.separated w (hs.2 hw) v (hs.2 hv) hwv (X.down_closed hs.1
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _))⟩
  simpa using hs.2

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)
  [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]

/-- A gluing without neighbourhoods of its vertices collapses onto the dual spine. -/
theorem polyhedronCollapses_truncated
    {c : Finset ((secondSubdivision K).Vertices → ℝ) → (secondSubdivision K).Vertices → ℝ}
    (hc : IsCentreMap (SpineModels.realise
      (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex) c) :
    PolyhedronCollapses (HandleCalculus.derivedNhd (SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex) c
          (SpineModels.corner '' K.originalVertices)ᶜ) K.dualSpineComplex.space := by
  classical
  set X := SpineModels.realise
    (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex
  let C : Set ((secondSubdivision K).Vertices → ℝ) :=
    {x ∈ X.space | ∀ v ∈ K.originalVertices, x v = 0}
  have hcorner : ∀ i, {SpineModels.corner i} ∈ X.faces →
      (SpineModels.corner i ∈ C ↔ i ∉ K.originalVertices) := fun i hi => by
    refine ⟨fun h ho => ?_, fun h =>
      ⟨X.convexHull_subset_space hi (subset_convexHull ℝ _ (by simp)), fun v hv => ?_⟩⟩
    · simpa [SpineModels.corner] using h.2 i ho
    · exact Pi.single_eq_of_ne (fun e : v = i => h (e ▸ hv)) 1
  have hC : fullSet X C = C := by
    refine subset_antisymm (iUnion₂_subset fun s hs x hx => ⟨X.convexHull_subset_space hs.1 hx,
      fun v hv => ?_⟩) fun x hx => ?_
    · exact convexHull_min (t := {z : (secondSubdivision K).Vertices → ℝ | z v = 0})
        (fun z hz => (hs.2 hz).2 v hv)
        (convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v).isLinear 0) hx
    · obtain ⟨h0, h1, hf⟩ := SpineModels.mem_space_realise_iff.1 hx.1
      set S := Finset.univ.filter fun i => x i ≠ 0
      have hz : ∀ i, i ∉ S → x i = 0 := fun i hi => by simpa [S] using hi
      refine mem_iUnion₂.2 ⟨S.image SpineModels.corner,
        ⟨SpineModels.image_corner_mem_faces_iff.2 hf, fun z hzS => ?_⟩, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hzS)
        refine (hcorner i (X.down_closed (SpineModels.image_corner_mem_faces_iff.2 hf)
          (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hi))
          (Finset.singleton_nonempty _))).2 fun ho => ?_
        exact (Finset.mem_filter.1 hi).2 (hx.2 i ho)
      · have hsum : ∑ i ∈ S, x i = 1 := by
          rw [← h1]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i hi
        have hx' : ∑ i ∈ S, x i • SpineModels.corner i = x := by
          rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hz i hi, zero_smul]]
          ext j
          simp [SpineModels.corner, Finset.sum_apply, Pi.single_apply]
        rw [← hx']
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hsum fun i hi =>
          subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hN : HandleCalculus.derivedNhd X c (SpineModels.corner '' K.originalVertices)ᶜ =
      HandleCalculus.derivedNhd X c C := HandleCalculus.derivedNhd_congr fun z hz => by
    obtain ⟨a, -, ha⟩ := SpineModels.mem_faces_realise_iff.1 hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (ha ▸ Finset.mem_singleton_self z)
    rw [hcorner i hz, mem_compl_iff, SpineModels.corner_injective.mem_set_image]
  rw [hN]
  exact HandleCalculus.polyhedronCollapses_trans
    (HandleCalculus.polyhedronCollapses_derivedNhd (SpineModels.finite_faces_realise _) hc hC)
    K.polyhedronCollapses_dualSpineComplex

/-- The dual spine has a copy in a standard space, a special polyhedron. -/
theorem exists_standard_realisation [Finite σ] [Nonempty σ] :
    ∃ (X : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)) (R : K.space → Fin X.1 → ℝ),
      X.2.faces.Finite ∧ K.IsSpineRealisation R X.2 ∧ IsSpecialPolyhedron X.2.space := by
  classical
  let L : ((secondSubdivision K).Vertices → ℝ) →ₗ[ℝ]
      Fin (Fintype.card (secondSubdivision K).Vertices) → ℝ :=
    LinearMap.funLeft ℝ ℝ (Fintype.equivFin (secondSubdivision K).Vertices).symm
  have hL : Injective L :=
    LinearMap.funLeft_injective_of_surjective ℝ ℝ _ (Equiv.surjective _)
  let X := K.dualSpineComplex.imageOfInjOn L hL.injOn
  have h := K.isSpineRealisation_secondWeights
  have hXR : K.IsSpineRealisation (L ∘ K.secondWeights) X := by
    refine ⟨fun x hx y hy he => h.injOn hx hy (hL he), fun t => ?_, ?_⟩
    · exact (isPiecewiseAffineOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap
        univ).comp (h.isPiecewiseAffineOn t) fun _ _ => trivial
    · rw [image_comp, h.image_eq, space_imageOfInjOn]
  refine ⟨⟨_, X⟩, L ∘ K.secondWeights,
    finite_faces_imageOfInjOn _ L hL.injOn (SpineModels.finite_faces_realise _), hXR, ?_⟩
  have := K.compactSpace_spineSet
  have hc : Continuous fun x : K.spineSet => (⟨L (K.secondWeights x),
      hXR.image_eq.subset (mem_image_of_mem _ x.2)⟩ : X.space) :=
    ((L.continuous_of_finiteDimensional.comp
      K.continuous_secondWeights).comp continuous_subtype_val).subtype_mk _
  let θ := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨fun x y h => Subtype.ext (hXR.injOn x.2 y.2 (congrArg Subtype.val h)),
      fun z => let ⟨x, hx, hxz⟩ := hXR.image_eq.superset z.2; ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩)
  exact SpinePointKinds.isSpecialPolyhedron_of_homeomorph θ.symm K.isSpecialPolyhedron_spineSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M : SimplicialComplex ℝ E} {Q : Set E}

/-- **Homeomorphic gluings have special spines.**  When the dual spine of a gluing is carried
piecewise affinely onto a spine of a manifold, each gluing of the same punctured space has a dual
spine that is realised by a special spine of the manifold. -/
theorem exists_isSpecialSpine_of_homeomorph [Finite σ] [Nonempty σ]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥K.offVertices] (hQ : IsSpine M Q)
    {f : ((secondSubdivision K).Vertices → ℝ) → E}
    (hf : IsPiecewiseAffineBijOn f K.dualSpineComplex.space Q) {ρ : Type} [Finite ρ]
    {A : TetrahedralGluing ρ} (e : ↥A.offVertices ≃ₜ ↥K.offVertices) :
    ∃ (X : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)) (R : A.space → Fin X.1 → ℝ),
      X.2.faces.Finite ∧ A.IsSpineRealisation R X.2 ∧ IsSpecialSpine M X.2 := by
  classical
  let := Fintype.ofFinite (secondSubdivision A).Vertices
  set X := SpineModels.realise
    (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex
  set Y := SpineModels.realise
    (secondSubdivision A).simplicialComplex.toPreAbstractSimplicialComplex
  have hX : X.faces.Finite := SpineModels.finite_faces_realise _
  have hY : Y.faces.Finite := SpineModels.finite_faces_realise _
  let := e.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  -- the polyhedra are matched, original vertices onto original vertices
  obtain ⟨hfX, hfY, g, hg, hgV⟩ : fullSet X (SpineModels.corner '' K.originalVertices) =
        SpineModels.corner '' K.originalVertices ∧
      fullSet Y (SpineModels.corner '' A.originalVertices) =
        SpineModels.corner '' A.originalVertices ∧
      ∃ g, IsPiecewiseAffineBijOn g Y.space X.space ∧
        g '' (SpineModels.corner '' A.originalVertices) =
          SpineModels.corner '' K.originalVertices := by
    let : LinearOrder ((secondSubdivision K).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
    let : LinearOrder ((secondSubdivision A).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
    have hV := (K.originalVertices.toFinite.image SpineModels.corner).coe_toFinset
    have hV' := (A.originalVertices.toFinite.image SpineModels.corner).coe_toFinset
    obtain ⟨a⟩ := exists_homeomorph_offVertices hV
    obtain ⟨b⟩ := exists_homeomorph_offVertices hV'
    let := a.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
    let := b.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
    have hX := hasConeStars_secondSubdivision K hV
    have hY := hasConeStars_secondSubdivision A hV'
    have h := exists_bijOn_of_homeomorph hY hX (b.trans (e.trans a.symm))
    have h₁ := hX.fullSet_eq
    have h₂ := hY.fullSet_eq
    rw [hV] at h h₁
    rw [hV'] at h h₂
    exact ⟨h₁, h₂, h⟩
  -- so are the truncated gluings
  obtain ⟨c, hc⟩ := exists_isCentreMap X
  obtain ⟨d, hd⟩ := exists_isCentreMap Y
  obtain ⟨W, hW, hWs, hKW⟩ := K.exists_truncated hc
  obtain ⟨U, hU, hUs, hAU⟩ := A.exists_truncated hd
  have hcolW := hWs ▸ K.polyhedronCollapses_truncated hc
  have hcolU := hUs ▸ A.polyhedronCollapses_truncated hd
  obtain ⟨h, hh, -, -, hhN⟩ := HandleCalculus.exists_bijOn_derivedNhd_image hY hX hd hc
    hfY hfX hg hgV
  rw [← hUs, ← hWs] at hhN
  have hhU : IsPiecewiseAffineBijOn h U.space W.space := by
    have hsub : U.space ⊆ Y.space := hUs ▸ HandleCalculus.derivedNhd_subset_space hd
    exact hhN ▸ ⟨hh.isPiecewiseAffineOn.mono hsub, (hh.bijOn.injOn.mono hsub).bijOn_image⟩
  -- the truncated gluing is the frame of the spine
  obtain ⟨N, hN, -, hcolN, ⟨⟨Q, hQf, rfl⟩, hQN, -⟩, hspine, -⟩ := exists_spineFrame hQ
  have hspec := K.isSpecialPolyhedron_dualSpineComplex
  have hspecQ : IsSpecialPolyhedron Q.space := by
    have := hspec.1.2.1
    exact SpinePointKinds.isSpecialPolyhedron_of_homeomorph
      ((hf.isPiecewiseAffineOn.1.mapsToRestrict hf.bijOn.mapsTo).homeoOfEquivCompactToT2
        (f := hf.bijOn.equiv)).symm hspec
  obtain ⟨k, hk, -⟩ := exists_bijOn_of_collapses hW hN (SpineModels.finite_faces_realise _) hQf
    hKW hQN hspec hspecQ hf hcolW hcolN
  have hkh := hk.comp hhU
  -- so the manifold collapses onto a copy of the other dual spine
  have hcol := HandleCalculus.polyhedronCollapses_image (X := U.space) (f := k ∘ h)
    ⟨hkh.bijOn.injOn, U, rfl, isPLMap_of_isPiecewiseAffineOn hU.1 hkh.isPiecewiseAffineOn
      fun _ => rfl⟩ subset_rfl hcolU
  rw [hkh.bijOn.image_eq] at hcol
  have hR : (k ∘ h) '' A.dualSpineComplex.space ⊆ N.space \ (N.boundary 3).space := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hkh.bijOn.mapsTo (hAU hx).1, fun hb => (hAU hx).2 ?_⟩
    obtain ⟨q, hq, hinv⟩ := exists_symm_space hU.1 hkh
    rw [← plBoundary_eq_space_boundary hN.1 (isPLManifoldSet_of_links hN)] at hb
    rw [← plBoundary_eq_space_boundary hU.1 (isPLManifoldSet_of_links hU)]
    exact hinv.1 (hAU hx).1 ▸ HandleCalculus.image_mem_plBoundary ⟨N, hN.1, rfl⟩ hq hb
  obtain ⟨R, hRf, hRs⟩ := HandleCalculus.exists_triangulation_of_polyhedronCollapses hcol
  have hρ : Nonempty ρ := by
    obtain ⟨⟨p, hp⟩⟩ := K.isSpecialPolyhedron_spineSet.1.1
    have hp' : p ∈ K.offVertices := fun hv => one_ne_zero
      (((K.spaceGap_eq_one_iff p).2 hv).symm.trans ((K.spaceGap_eq_zero_iff p).2 hp))
    exact ⟨(Quot.mk_surjective (e.symm ⟨p, hp'⟩).1).choose.1⟩
  obtain ⟨Z, S, hZ, hS, hZs⟩ := A.exists_standard_realisation
  have hAR : IsPiecewiseAffineBijOn (k ∘ h) A.dualSpineComplex.space R.space := by
    have hsub : A.dualSpineComplex.space ⊆ U.space := fun x hx => (hAU hx).1
    exact hRs ▸ ⟨hkh.isPiecewiseAffineOn.mono hsub, (hkh.bijOn.injOn.mono hsub).bijOn_image⟩
  obtain ⟨i⟩ := nonempty_plEquiv_of_isSpineRealisation hZ (SpineModels.finite_faces_realise _) hS
    A.isSpineRealisation_secondWeights
  obtain ⟨j⟩ := HandleCalculus.nonempty_plEquiv_of_bijOn (SpineModels.finite_faces_realise _) hRf
    hAR
  exact ⟨Z, S, hZ, hS, hZs, R, hspine _ (hRs ▸ hR) (hRs ▸ hcol), ⟨i.trans j⟩⟩

end TetrahedralGluing

end
