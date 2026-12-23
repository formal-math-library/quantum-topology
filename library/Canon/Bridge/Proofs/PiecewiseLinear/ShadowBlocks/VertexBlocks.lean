/-
The bijection of the blocks at corresponding vertices of two shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockTransfer
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.JunctionRecentring
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexLinks
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexSigns
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Vertex

/-!
# The blocks of vertices

Let two 4-manifolds contain flat simple polyhedra as full subcomplexes, an isomorphism between
these respecting the centres.  At each vertex of the polyhedron the isomorphism extends to a
bijection of the blocks that keeps the orientation and carries the meets with the blocks of the
edges and triangles at the vertex onto the corresponding meets.

## Main results

* `HandleCalculus.exists_extension_sign_one`: the extension to the links with a positive cone.
* `HandleCalculus.exists_vertexBlock`: the bijection of blocks.
-/

noncomputable section

open Set Function Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso fullSet_derived)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F} {v : E}

/-- A face without one of its vertices lies in the link of that vertex. -/
private theorem erase_mem_link {G : Type*} [DecidableEq G] [AddCommGroup G] [Module ℝ G]
    {T : SimplicialComplex ℝ G} {w : G} {r : Finset G} (hr : r ∈ T.faces) (hwr : w ∈ r)
    (hrc : r.card = 5) : r.erase w ∈ (T.link {w}).faces :=
  ⟨T.down_closed hr (Finset.erase_subset w r)
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hwr]; omega)),
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase w r),
    by rw [← Finset.insert_eq, Finset.insert_erase hwr]; exact hr⟩

/-- The faces of a derived subdivision have no more vertices than those of the complex. -/
private theorem card_le_derived {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [DecidableEq G] {T : SimplicialComplex ℝ G} {d : Finset G → G}
    (hd : IsCentreMap T d) (h : ∀ s ∈ T.faces, s.card ≤ 5) :
    ∀ s ∈ (derived T d hd).faces, s.card ≤ 5 := fun s hs ↦ by
  obtain ⟨t, ht, hst⟩ := (isSubdivision_derived hd).exists_face s hs
  exact card_le_of_cover (finite_singleton t) (by simpa using h t ht)
    ((derived T d hd).indep hs) (by simpa using convexHull_min hst (convex_convexHull ℝ _))

/-- A chart, a reflection fixed on the polyhedron and an extension of the isomorphism at
corresponding vertices give an extension whose cone keeps the orientation. -/
theorem exists_extension_sign_one (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ 5) (hK'c : ∀ s ∈ K'.faces, s.card ≤ 5)
    (ω : K.Orientation 4) (ω' : K'.Orientation 4) (hv : ({v} : Finset E) ∈ K.faces) {v' : F}
    (hv' : ({v'} : Finset F) ∈ K'.faces) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁') {q : E → Fin 4 → ℝ} {ρ : E → E}
    (hq : IsPiecewiseAffineBijOn q ((derived K c hc).link {v}).space (Metric.sphere 0 1))
    (hρ : IsPiecewiseAffineBijOn ρ ((derived K c hc).link {v}).space
      ((derived K c hc).link {v}).space)
    (hρq : ∀ y ∈ ((derived K c hc).link {v}).space,
      q (ρ y) = Function.update (q y) 3 (-(q y 3)))
    {q' : F → Fin 4 → ℝ}
    (hq' : IsPiecewiseAffineBijOn q' ((derived K' c' hc').link {v'}).space (Metric.sphere 0 1))
    {Q : Set E} (hρQ : EqOn ρ id Q) {Φ₀ : E → F}
    (hΦ₀ : IsPiecewiseAffineBijOn Φ₀ ((derived K c hc).link {v}).space
      ((derived K' c' hc').link {v'}).space)
    {i : E → E} (hi : IsPiecewiseAffineBijOn i ((derived K c hc).link {v}).space
      (upperLink (derived K c hc) c₁ hc₁ {v}).space)
    (hiinv : InvOn i (eraseMap {v} hc₁) (upperLink (derived K c hc) c₁ hc₁ {v}).space
      ((derived K c hc).link {v}).space)
    {i' : F → F} (hi' : IsPiecewiseAffineBijOn i' ((derived K' c' hc').link {v'}).space
      (upperLink (derived K' c' hc') c₁' hc₁' {v'}).space) :
    ∃ (Φ : E → F) (H : E → F),
      IsPiecewiseAffineBijOn Φ ((derived K c hc).link {v}).space
        ((derived K' c' hc').link {v'}).space ∧ EqOn Φ Φ₀ Q ∧
      IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {v})
        (dualCell (derived K' c' hc') c₁' {v'}) ∧
      (∀ y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space, ∀ t ∈ Icc (0 : ℝ) 1,
        H (v + t • (y - v)) = v' + t • (i' (Φ (eraseMap {v} hc₁ y)) - v')) ∧
      HasSign ω ω' H (dualCell (derived K c hc) c₁ {v}) 1 := by
  have hvD := singleton_mem_derived_of_vertex hv (hc := hc)
  have hvD' := singleton_mem_derived_of_vertex hv' (hc := hc')
  have hE := isPiecewiseAffineBijOn_eraseMap_link hK hv hc₁
  have hE' := isPiecewiseAffineBijOn_eraseMap_link hK' hv' hc₁'
  obtain ⟨P, -, hP, hPs, hconn, -, hne, -⟩ :=
    exists_chart_vertexCone (finite_derived hK) hvD (hq.comp hE)
  obtain ⟨P', -, hP', hP's, -, -, -, -⟩ :=
    exists_chart_vertexCone (finite_derived hK') hvD' (hq'.comp hE')
  have hPK : P.space ⊆ K.space :=
    hPs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
  have hP'K : P'.space ⊆ K'.space :=
    hP's ▸ (dualCell_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.le
  obtain ⟨H, hH, -, hHval⟩ :=
    exists_vertexCone (finite_derived hK) hvD hvD' hne (hi'.comp (hΦ₀.comp hE))
  rw [← hPs, ← hP's] at hH
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign (m := 3) hK hK' hKc hK'c ω ω' hP hconn hPK
    hP'.1 hP'K hH
  rcases hε with rfl | rfl
  · exact ⟨Φ₀, H, hΦ₀, fun _ _ ↦ rfl, hPs ▸ hP's ▸ hH, fun y hy t ht ↦ hHval y hy t ht,
      hPs ▸ hsign⟩
  obtain ⟨R, hR, hRval, hRsign⟩ := exists_reflectionCone (m := 3) hK hKc ω hv hc₁ hq hi hiinv hρ
    hρq
  rw [← hPs] at hR hRsign
  have hsign' := hRsign.comp_bijOn hK hK hKc hKc hP.1 hP.1 hPK hPK hR hH.isPiecewiseAffineOn hsign
  rw [show (-1 : ℝ) * -1 = 1 by norm_num] at hsign'
  refine ⟨Φ₀ ∘ ρ, H ∘ R, hΦ₀.comp hρ, fun y hy ↦ congrArg Φ₀ (hρQ hy),
    hPs ▸ hP's ▸ hH.comp hR, fun y hy t ht ↦ ?_, hPs ▸ hsign'⟩
  have hy' : i (ρ (eraseMap {v} hc₁ y)) ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space :=
    hi.bijOn.mapsTo (hρ.bijOn.mapsTo (hE.bijOn.mapsTo hy))
  simp only [Function.comp_apply]
  rw [hRval y hy t ht, hHval _ hy' t ht]
  simp only [Function.comp_apply]
  rw [hiinv.2 (hρ.bijOn.mapsTo (hE.bijOn.mapsTo hy))]

/-- **The blocks of vertices.**  The isomorphism of two shadows extends to the blocks of a vertex
and of its image, keeping the orientation and carrying the meets with the blocks of the edges and
triangles at the vertex onto each other. -/
theorem exists_vertexBlock (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4) (ω' : K'.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hv : ({v} : Finset E) ∈ K.faces) (hvX : v ∈ X) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {v})
        (dualCell (derived K' c' hc') c₁' {f v}) ∧
      EqOn H f (X ∩ dualCell (derived K c hc) c₁ {v}) ∧
      HasSign ω ω' H (dualCell (derived K c hc) c₁ {v}) 1 ∧
      ∀ τ ∈ K.faces, {v} ⊂ τ → (τ : Set E) ⊆ X →
        H '' dualCell (derived K c hc) c₁ {v, c τ} =
          dualCell (derived K' c' hc') c₁' {f v, f (c τ)} := by
  classical
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hK'c : ∀ s ∈ K'.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK' hs
  have hfull₁ := fullSet_derived hc hfull
  have hfull₁' := fullSet_derived hc' hfull'
  obtain ⟨hiso₁, haff₁⟩ := derived_isVertexIso hc hc' hfull hfull' hiso haff hcc
  have hvA : ({v} : Finset E) ∈ (restrict K X).faces := ⟨hv, by simpa using hvX⟩
  have hv' : ({f v} : Finset F) ∈ K'.faces ∧ f v ∈ X' := by
    have h := hiso.image_mem hvA
    rw [Finset.image_singleton] at h
    exact ⟨h.1, by simpa using h.2⟩
  have hvD := singleton_mem_derived_of_vertex hv (hc := hc)
  have hvD' := singleton_mem_derived_of_vertex hv'.1 (hc := hc')
  have hvM : ({v} : Finset E) ∈ (restrict (derived K c hc) X).faces := ⟨hvD, by simpa using hvX⟩
  have hE := isPiecewiseAffineBijOn_eraseMap_link hK.1 hv hc₁
  have hE' := isPiecewiseAffineBijOn_eraseMap_link hK'.1 hv'.1 hc₁'
  -- the local pairs
  have hKW : ∀ᶠ y in nhds v, y ∈ (derived K c hc).space ↔ y ∈ K.space :=
    .of_forall fun y ↦ by rw [(isSubdivision_derived hc).space_eq]
  have hKW' : ∀ᶠ y in nhds (f v), y ∈ (derived K' c' hc').space ↔ y ∈ K'.space :=
    .of_forall fun y ↦ by rw [(isSubdivision_derived hc').space_eq]
  have hMX : ∀ᶠ y in nhds v, y ∈ (restrict (derived K c hc) X).space ↔ y ∈ X :=
    .of_forall fun y ↦ by rw [space_restrict, hfull₁]
  have hMX' : ∀ᶠ y in nhds (f v), y ∈ (restrict (derived K' c' hc') X').space ↔ y ∈ X' :=
    .of_forall fun y ↦ by rw [space_restrict, hfull₁']
  have hsub : (restrict (derived K c hc) X).faces ⊆ (derived K c hc).faces := fun _ h ↦ h.1
  have hsub' : (restrict (derived K' c' hc') X').faces ⊆ (derived K' c' hc').faces :=
    fun _ h ↦ h.1
  have hvM' : ({f v} : Finset F) ∈ (restrict (derived K' c' hc') X').faces :=
    ⟨hvD', by simpa using hv'.2⟩
  have hlinkX : ((restrict (derived K c hc) X).link {v}).space ⊆ X := fun y hy ↦ by
    rw [← hfull₁, ← space_restrict]
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    exact (restrict (derived K c hc) X).convexHull_subset_space hs.1 hys
  have himg := image_link_of_vertexIso hiso₁ hvM
  have hφ : IsPiecewiseAffineBijOn f ((restrict (derived K c hc) X).link {v}).space
      ((restrict (derived K' c' hc') X').link {f v}).space := by
    refine ⟨hf.isPiecewiseAffineOn.mono hlinkX, ?_⟩
    rw [← image_space_of_vertexIso himg fun s hs ↦ haff₁ s hs.1]
    exact (hf.bijOn.injOn.mono hlinkX).bijOn_image
  obtain ⟨q, ρ, hq, hρ, hρQ, hρq⟩ :=
    exists_linkPair_reflection hX hvX (finite_derived hK.1) hsub hvM hKW hMX
  obtain ⟨q', -, hq', -⟩ :=
    exists_linkPair_reflection hX' hv'.2 (finite_derived hK'.1) hsub' hvM' hKW' hMX'
  obtain ⟨Φ₀, hΦ₀, hΦ₀f⟩ := exists_linkPair_extension hX hvX hX' hv'.2 (finite_derived hK.1) hsub
    hvM hKW hMX (finite_derived hK'.1) hsub' hvM' hKW' hMX' hφ
  obtain ⟨i, hi, hiinv⟩ := exists_symm_space (finite_upperLink (finite_derived hK.1)) hE
  obtain ⟨i', hi', hi'inv⟩ := exists_symm_space (finite_upperLink (finite_derived hK'.1)) hE'
  obtain ⟨Φ, H₁, hΦ, hΦf, hH₁, hH₁val, hH₁sign⟩ := exists_extension_sign_one hK.1 hK'.1 hKc hK'c
    ω ω' hv hv'.1 hc₁ hc₁' hq hρ hρq hq' hρQ hΦ₀ hi ⟨hiinv.1, hiinv.2⟩ hi'
  replace hΦf : EqOn Φ f ((restrict (derived K c hc) X).link {v}).space := fun y hy ↦
    (hΦf hy).trans (hΦ₀f hy)
  -- exact junctions on the links
  set U := starCentres K c X v 2
  set W := starCentres K c X v 3
  have hUW : Disjoint U W := disjoint_left.2 fun _ ⟨τ, hτ, _, _, hτn, he⟩ ⟨σ, hσ, _, _, hσn, he'⟩ ↦
    absurd (hc.injOn hτ hσ (he.trans he'.symm)) fun h ↦ by simp [h, hσn] at hτn
  have hV : ∀ {z : E}, z ∈ U ∪ W ↔ ({z} : Finset E) ∈ ((derived K c hc).link {v}).faces ∧ z ∈ X :=
    mem_starCentres_union_iff hfull hX.1 hv
  have hQfaces : {t ∈ ((derived K c hc).link {v}).faces | (t : Set E) ⊆ U ∪ W} =
      ((restrict (derived K c hc) X).link {v}).faces := by
    rw [faces_link_restrict hvX]
    exact Set.ext fun t ↦ and_congr_right fun ht ↦ coe_subset_starCentres_iff hfull hX.1 hv ht
  have hQmem : ∀ {t : Finset E}, t ∈ ((derived K c hc).link {v}).faces → (t : Set E) ⊆ U ∪ W →
      convexHull ℝ (t : Set E) ⊆ ((restrict (derived K c hc) X).link {v}).space := fun ht htV ↦
    ((restrict (derived K c hc) X).link {v}).convexHull_subset_space (hQfaces.subset ⟨ht, htV⟩)
  have hQimage : ∀ {t : Finset E}, t ∈ ((derived K c hc).link {v}).faces →
      (t : Set E) ⊆ U ∪ W → t.image Φ = t.image f := fun ht htV ↦
    Finset.image_congr fun z hz ↦ hΦf (hQmem ht htV (subset_convexHull ℝ _ hz))
  have hVimage : ∀ z ∈ U ∪ W, Φ z = f z := fun z hz ↦
    hΦf (hQmem (hV.1 hz).1 (by simpa using hz) (subset_convexHull ℝ _ (by simp)))
  have hiso' : {t ∈ ((derived K' c' hc').link {f v}).faces | (t : Set F) ⊆ Φ '' (U ∪ W)} =
      Finset.image Φ '' {t ∈ ((derived K c hc).link {v}).faces | (t : Set E) ⊆ U ∪ W} := by
    have h1 : Finset.image Φ '' {t ∈ ((derived K c hc).link {v}).faces | (t : Set E) ⊆ U ∪ W} =
        ((restrict (derived K' c' hc') X').link {f v}).faces := by
      rw [himg, ← hQfaces]
      exact image_congr fun t ht ↦ hQimage ht.1 ht.2
    rw [h1, faces_link_restrict hv'.2]
    refine Set.ext fun t ↦ and_congr_right fun ht ↦
      ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := h hz
      rw [hVimage w hw]
      exact hf.bijOn.mapsTo (hV.1 hw).2
    · have hz' : ({z} : Finset F) ∈ ((restrict (derived K' c' hc') X').link {f v}).faces := by
        rw [faces_link_restrict hv'.2]
        exact ⟨((derived K' c' hc').link {f v}).down_closed ht (Finset.singleton_subset_iff.2 hz)
          (Finset.singleton_nonempty z), by simpa using h hz⟩
      obtain ⟨r, ⟨hr, hrV⟩, hre⟩ := h1.superset hz'
      obtain ⟨w, hw⟩ := ((derived K c hc).link {v}).nonempty_of_mem_faces hr
      exact ⟨w, hrV hw, Finset.mem_singleton.1 (hre ▸ Finset.mem_image_of_mem Φ hw)⟩
  obtain ⟨g, k, hg, hk, hgfix, hkfix, hexact, hcells⟩ := exists_exact
    (finite_link (finite_derived hK.1) _) (finite_link (finite_derived hK'.1) _)
    (isCentreMap_link hc₁ _) (isCentreMap_link hc₁' _) hΦ hUW (fun w hw ↦ (hV.1 hw).1)
    (fun _ hu _ hw h ↦ starCentres_separated hu hw h)
    (fun _ hu _ hw h ↦ starCentres_separated hu hw h) hiso'
    (fun t ht htV ↦ (haff₁ t (hQfaces.subset ⟨ht, htV⟩).1).imp fun a ha ↦
      ((hΦf.mono (hQmem ht htV)).trans ha))
    (fun t ht htV ↦ by
      rw [hQimage ht htV, hcent t (hQfaces.subset ⟨ht, htV⟩).1,
        hΦf (hQmem ht htV (openFace_subset_convexHull t (hc₁ t ht.1)))])
  -- top faces off the polyhedra
  obtain ⟨u, hu, hvu, huc, huX⟩ := exists_topFace_avoiding hK.1 hfull hX.1 hK hc hv
  obtain ⟨u', hu', hvu', hu'c, hu'X⟩ :=
    exists_topFace_avoiding hK'.1 hfull' hX'.1 hK' hc' hv'.1
  obtain ⟨G, hG, hGval, hGsign⟩ := exists_linkCone (m := 3) hK.1 hKc ω hv hc₁ hq hi
    ⟨hiinv.1, hiinv.2⟩ hg (card_le_derived hc hKc) hu hvu huc
    (hgfix _ (erase_mem_link hu hvu huc) (disjoint_left.2 fun z hz hzV ↦
      huX z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz) (hV.1 hzV).2))
  obtain ⟨G', hG', hG'val, hG'sign⟩ := exists_linkCone (m := 3) hK'.1 hK'c ω' hv'.1 hc₁' hq' hi'
    ⟨hi'inv.1, hi'inv.2⟩ hk (card_le_derived hc' hK'c) hu' hvu' hu'c
    (hkfix _ (erase_mem_link hu' hvu' hu'c) (disjoint_left.2 fun z hz hzV ↦ by
      obtain ⟨w, hw, rfl⟩ := hzV
      refine hu'X _ (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz) ?_
      rw [hVimage w hw]
      exact hf.bijOn.mapsTo (hV.1 hw).2))
  obtain ⟨P, -, hP, hPs, -, -, hne, -⟩ :=
    exists_chart_vertexCone (finite_derived hK.1) hvD (hq.comp hE)
  obtain ⟨P', -, hP', hP's, -, -, -, -⟩ :=
    exists_chart_vertexCone (finite_derived hK'.1) hvD' (hq'.comp hE')
  have hPK : P.space ⊆ K.space :=
    hPs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
  have hP'K : P'.space ⊆ K'.space :=
    hP's ▸ (dualCell_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.le
  have hsign : HasSign ω ω' (G' ∘ H₁ ∘ G) (dualCell (derived K c hc) c₁ {v}) 1 := by
    rw [← hPs] at hG hH₁ hGsign hH₁sign ⊢
    rw [← hP's] at hG' hH₁ hG'sign
    have h₁ := hGsign.comp_bijOn (m := 3) hK.1 hK.1 hKc hKc hP.1 hP.1 hPK hPK hG
      hH₁.isPiecewiseAffineOn hH₁sign
    simpa using h₁.comp_bijOn (m := 3) hK.1 hK'.1 hKc hK'c hP.1 hP'.1 hPK hP'K (hH₁.comp hG)
      hG'.isPiecewiseAffineOn hG'sign
  -- the values along the radii
  have hval : ∀ y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space, ∀ t ∈ Icc (0 : ℝ) 1,
      (G' ∘ H₁ ∘ G) (v + t • (y - v)) =
        f v + t • (i' ((k ∘ Φ ∘ g) (eraseMap {v} hc₁ y)) - f v) := fun y hy t ht ↦ by
    have hEy := hE.bijOn.mapsTo hy
    have hgy := hg.bijOn.mapsTo hEy
    simp only [Function.comp_apply]
    rw [hGval y hy t ht, hH₁val _ (hi.bijOn.mapsTo hgy) t ht,
      hG'val _ (hi'.bijOn.mapsTo (hΦ.bijOn.mapsTo (hE.bijOn.mapsTo (hi.bijOn.mapsTo hgy)))) t ht,
      hiinv.2 hgy, hi'inv.2 (hΦ.bijOn.mapsTo hgy)]
  refine ⟨G' ∘ H₁ ∘ G, hG'.comp (hH₁.comp hG), fun x hx ↦ ?_, hsign, fun τ hτ hvτ hτX ↦ ?_⟩
  · -- on the polyhedron
    have hXchain : X = chainSet (derived K c hc) c₁ {r | (r : Set E) ⊆ X} := by
      rw [chainSet_eq_biUnion (S := {r | (r : Set E) ⊆ X}) hc₁
        fun r hr q hq _ ↦ (Finset.coe_subset.2 hq).trans hr]
      exact hfull₁.symm
    have hxS : x ∈ chainSet (derived K c hc) c₁ {r | v ∈ r ∧ (r : Set E) ⊆ X} := by
      have h : x ∈ chainSet (derived K c hc) c₁ {r | ({v} : Finset E) ⊆ r} ∩
          chainSet (derived K c hc) c₁ {r | (r : Set E) ⊆ X} :=
        ⟨dualCell_eq_chainSet.subset hx.2, hXchain.subset hx.1⟩
      rw [chainSet_inter hc₁] at h
      refine chainSet_mono ?_ h
      exact fun r hr ↦ ⟨Finset.singleton_subset_iff.1 hr.1, hr.2⟩
    obtain ⟨s, hs, hsX, hvs⟩ := exists_triangle hK.1 hfull hX.1 hv hvX
    have hcsL := hV.1 (show c s ∈ U ∪ W from (mem_starCentres_union_iff (hc := hc) hfull hX.1 hv).2
      ⟨singleton_centre_mem_link hv hs hvs, (GluingSpines.centre_mem_iff hc hfull hs).2 hsX⟩)
    have hpair : insert v ({c s} : Finset E) ∈ (derived K c hc).faces := by
      rw [Finset.insert_eq]
      exact hcsL.1.2.2
    have hnep : (chainSet (derived K c hc) c₁
        ({r | v ∈ r ∧ (r : Set E) ⊆ X} \ {({v} : Finset E)})).Nonempty := by
      refine ⟨c₁ (insert v {c s}), mem_iUnion₂.2
        ⟨{insert v {c s}}, ⟨⟨by simp [hpair], by simp⟩, ?_⟩, by simp⟩⟩
      rw [Finset.coe_singleton, singleton_subset_iff]
      refine ⟨⟨Finset.mem_insert_self _ _, ?_⟩,
        fun h ↦ Finset.disjoint_singleton_left.1 hcsL.1.2.1 ?_⟩
      · rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
        exact ⟨hvX, hcsL.2⟩
      · have : c s ∈ ({v} : Finset E) := mem_singleton_iff.1 h ▸ (by simp)
        rw [Finset.mem_singleton.1 this]
        exact Finset.mem_singleton_self v
    rw [chainSet_eq_coneOver hvD (show ({v} : Finset E) ∈ {r : Finset E | v ∈ r ∧ (r : Set E) ⊆ X}
        from ⟨Finset.mem_singleton_self v, by simpa using hvX⟩)
      (fun r hr ↦ Finset.singleton_subset_iff.2 hr.1) hnep, hc₁.apply_singleton hvD] at hxS
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hxS
    have hyS : y ∈ chainSet (derived K c hc) c₁ {r | {v} ⊂ r ∧ (r : Set E) ⊆ X} := by
      refine chainSet_mono ?_ hy
      exact (fun r hr ↦ ⟨(Finset.singleton_subset_iff.2 hr.1.1).ssubset_of_ne
        (Ne.symm hr.2), hr.1.2⟩)
    have hyb : y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space := by
      rw [space_upperLink hc₁]
      exact chainSet_mono (fun r hr ↦ hr.1) hyS
    obtain ⟨hfy, hQy, hcomm⟩ := apply_eraseMap hv hv'.1 hc₁ hc₁' hiso₁ haff₁ hcent hyS
    obtain ⟨p, hp, hyp⟩ := mem_space_iff.1 hQy
    have hpV := hQfaces.superset hp
    show (G' ∘ H₁ ∘ G) (v + t • (y - v)) = f (v + t • (y - v))
    rw [hval y hyb t ht, hexact p hpV.1 hpV.2 hyp, hΦf hQy, ← hcomm, hi'inv.1 hfy]
    -- affine on a face through the vertex
    obtain ⟨C, l, hC, hCS, hl, -, hl1, hye⟩ := exists_weights_of_mem_chainSet hc₁ hyS
    obtain ⟨r, hr, hle⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
    obtain ⟨a, ha⟩ := haff₁ r ⟨hC.1 r hr, (hCS hr).2⟩
    have hyr : y ∈ convexHull ℝ (r : Set E) := hye ▸ (convex_convexHull ℝ _).sum_mem
      (fun q _ ↦ hl q) hl1 fun q hq ↦ convexHull_mono (Finset.coe_subset.2 (hle q hq))
        (openFace_subset_convexHull q (hc₁ q (hC.1 q hq)))
    have hvr : v ∈ convexHull ℝ (r : Set E) :=
      subset_convexHull ℝ _ (Finset.singleton_subset_iff.1 (hCS hr).1.subset)
    rw [ha ((convex_convexHull ℝ _).add_smul_sub_mem hvr hyr ht), ha hvr, ha hyr]
    have hcombo := Convex.combo_affine_apply (f := (a : E →ᵃ[ℝ] F)) (x := v) (y := y)
      (show (1 - t) + t = 1 by ring)
    simp only [ContinuousAffineMap.coe_toAffineMap] at hcombo
    rw [show v + t • (y - v) = (1 - t) • v + t • y by module, hcombo]
    module
  · -- on the meets with the other blocks
    have hτV : c τ ∈ U ∪ W := (mem_starCentres_union_iff (hc := hc) hfull hX.1 hv).2
      ⟨singleton_centre_mem_link hv hτ hvτ, (GluingSpines.centre_mem_iff hc hfull hτ).2 hτX⟩
    have hne' : c τ ≠ v := fun h ↦ Finset.disjoint_singleton_left.1 (hV.1 hτV).1.2.1
      (by simp [h])
    have hfne : f (c τ) ≠ f v := fun h ↦ hne' (hf.bijOn.injOn (hV.1 hτV).2 hvX h)
    have hbase := dualCell_pair_subset_upperLink (v := v) (w := c τ) hc₁ hne'
    have hbase' := dualCell_pair_subset_upperLink (v := f v) (w := f (c τ)) hc₁' hfne
    have hD : EqOn (G' ∘ H₁ ∘ G) (i' ∘ (k ∘ Φ ∘ g) ∘ eraseMap {v} hc₁)
        (dualCell (derived K c hc) c₁ {v, c τ}) := fun x hx ↦ by
      simpa using hval x (hbase hx) 1 (by simp)
    rw [hD.image_eq, image_comp, image_comp, image_eraseMap_dualCell hK.1 hv hc₁ hne',
      hcells _ hτV, hVimage _ hτV, ← image_eraseMap_dualCell hK'.1 hv'.1 hc₁' hfne]
    exact (hi'inv.1.mono hbase').image_image

end HandleCalculus
