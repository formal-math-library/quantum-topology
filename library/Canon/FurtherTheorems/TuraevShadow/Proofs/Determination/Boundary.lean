/-
The boundaries of two 4-manifolds with an orientation-preserving PL homeomorphism.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Refinement
import Canon.Bridge.Proofs.PL.FaceHull
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelOrientation
import Canon.Lemmas.FurtherTheory.RegionGleam.Faces
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SurfaceBoundary
import Canon.FurtherTheorems.TuraevShadow.Proofs.Determination.Signs

/-!
# Smoothed boundaries of PL homeomorphic 4-manifolds

A piecewise affine bijection of compact oriented 4-manifolds with sign `1` restricts to a
homeomorphism of the boundaries that preserves the orientations of their smoothings.

## Main results

* `FurtherTheorems.ShadowExistence.exists_boundaryHomeomorph`: the restriction to the boundaries.
* `FurtherTheorems.ShadowExistence.homeomorphPreserves_of_hasSign`: it preserves orientations.
-/

open Set Filter Topology Function Geometry Geometry.SimplicialComplex HandleCalculus
open Canon Canon.Ends Canon.GluingSpines Canon.ShadowRow
open Geometry.SimplicialComplex.Orientation (simplexPoint simplexPoint_eq_sum)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ShadowExistence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {g : E → F}

/-- A piecewise affine bijection of manifolds restricts to a homeomorphism of the boundaries. -/
theorem exists_boundaryHomeomorph (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (hg : IsPiecewiseAffineBijOn g W.space W'.space) :
    ∃ e : (W.boundary 4).space ≃ₜ (W'.boundary 4).space, ∀ x, (e x : F) = g x := by
  have hsub : (W.boundary 4).space ⊆ W.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact W.convexHull_subset_space hs.1 hxs
  have hb : BijOn g (W.boundary 4).space (W'.boundary 4).space := by
    rw [← image_space_boundary (m := 3) hW hW' hg]
    exact (hg.bijOn.injOn.mono hsub).bijOn_image
  have : CompactSpace (W.boundary 4).space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (hW.1.subset fun s hs ↦ hs.1))
  have hc : Continuous (BijOn.equiv g hb) := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (hg.isPiecewiseAffineOn.1.mono hsub)) _
  exact ⟨hc.homeoOfEquivCompactToT2, fun x ↦ rfl⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An open face lies in the closed one. -/
theorem openFace_subset (t : Finset E) : openFace t ⊆ convexHull ℝ (t : Set E) := fun _ ⟨w, hw, h⟩ ↦
  Finset.mem_convexHull'.2 ⟨w, fun v hv ↦ (hw v hv).le, h⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Near an inner point of a maximal face a complex is that face. -/
theorem exists_nhds_facet {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {t : Finset E}
    (ht : t ∈ K.faces) (hmax : ∀ r ∈ K.faces, t ⊆ r → r = t) {y : E} (hy : y ∈ openFace t) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ K.space ∩ U ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨U, hU, hyU, h⟩ := FurtherTheory.RegionGleam.exists_star_nhds hK y
  refine ⟨U, hU, hyU, fun z ⟨hz, hzU⟩ ↦ ?_⟩
  obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hz
  have hyr := convexHull_subset_of_openFace_mem ht hr (subset_convexHull ℝ _) hy
    (h r hr ⟨z, hzU, hzr⟩)
  exact hmax r hr ((K.face_subset_face_iff ht hr).1 hyr) ▸ hzr

/-- **A small simplex at both boundaries.**  Every open part of the boundary has a small positive
simplex on it with a positive affine image on the other boundary; each has its facet in a
positively listed boundary tetrahedron. -/
theorem exists_positive_pair (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (oW : W.Orientation 4) (oW' : W'.Orientation 4)
    (hg : IsPiecewiseAffineBijOn g W.space W'.space) (hsign : HasSign oW oW' g W.space 1)
    {O : Set E} (hO : IsOpen O) (hne : ((W.boundary 4).space ∩ O).Nonempty) :
    ∃ (a : E) (u : Fin 4 → E) (a' : F) (u' : Fin 4 → F) (p : Fin 5 → E) (c c' : ℝ),
      (W.boundary 4).IsOrderedFace u ∧ oW.toFun (Fin.cons a u : Fin 5 → E) = 1 ∧
      (W'.boundary 4).IsOrderedFace u' ∧ oW'.toFun (Fin.cons a' u' : Fin 5 → F) = 1 ∧
      (∀ i : Fin 4, p i.succ ∈ convexHull ℝ (range u)) ∧
      p 0 ∈ convexHull ℝ (range (Fin.cons a u : Fin 5 → E)) ∧
      (∀ i : Fin 4, g (p i.succ) ∈ convexHull ℝ (range u')) ∧
      g (p 0) ∈ convexHull ℝ (range (Fin.cons a' u' : Fin 5 → F)) ∧
      0 < c ∧ oW.HasSignedVolume p c ∧ 0 < c' ∧ oW'.HasSignedVolume (g ∘ p) c' ∧
      convexHull ℝ (range p) ⊆ O ∧
      ∀ w ∈ _root_.stdSimplex ℝ (Fin 5), g (∑ i, w i • p i) = ∑ i, w i • g (p i) := by
  classical
  have hbs : (W.boundary 4).space ⊆ W.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact W.convexHull_subset_space hs.1 hxs
  obtain ⟨e, he⟩ := exists_boundaryHomeomorph hW hW' hg
  obtain ⟨x, hx, hxO⟩ := hne
  -- a point inside a tetrahedron of the second boundary
  obtain ⟨V, hV, hVO⟩ : ∃ V : Set F, IsOpen V ∧
      ∀ y : (W'.boundary 4).space, (y : F) ∈ V ↔ (e.symm y : E) ∈ O := by
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1
      (hO.preimage (continuous_subtype_val.comp e.symm.continuous))
    exact ⟨V, hV, fun y ↦ by rw [← mem_preimage (f := Subtype.val), hVe]; rfl⟩
  obtain ⟨s, ⟨-, t₀, ht₀, hst₀, ht₀c, hfree⟩, hxs⟩ := mem_space_iff.1 (e ⟨x, hx⟩).2
  have ht₀b : t₀ ∈ (W'.boundary 4).faces := ⟨ht₀, t₀, ht₀, subset_rfl, ht₀c, hfree⟩
  obtain ⟨y₀, hy₀V, hy₀⟩ := closure_nonempty_iff.1 ⟨_, LineField.mem_closure_inter_openFace
    (W'.nonempty_of_mem_faces ht₀) (convexHull_mono (Finset.coe_subset.2 hst₀) hxs) hV
    ((hVO _).2 (by rwa [e.symm_apply_apply]))⟩
  obtain ⟨w₀, ⟨hw₀, ht₀w₀, hw₀c⟩, huniq₀⟩ := hfree
  obtain ⟨V₀, hV₀, hy₀V₀, hV₀w⟩ := exists_nhds_free (m := 3) hW' ht₀ ht₀c hy₀ ht₀w₀
    fun r hr htr hrc ↦ huniq₀ r ⟨hr, htr, hrc⟩
  obtain ⟨V₁, hV₁, hy₀V₁, hV₁t⟩ := exists_nhds_facet (K := W'.boundary 4)
    (hW'.1.subset fun _ h ↦ h.1) ht₀b (fun r hr htr ↦ by
      obtain ⟨-, r', -, hrr', hr'c, -⟩ := id hr
      exact (Finset.eq_of_subset_of_card_le htr
        (ht₀c.symm ▸ (Finset.card_le_card hrr').trans hr'c.le)).symm) hy₀
  let x₀ := e.symm ⟨y₀, (W'.boundary 4).convexHull_subset_space ht₀b (openFace_subset t₀ hy₀)⟩
  have hgx₀ : g x₀ = y₀ := by rw [← he, e.apply_symm_apply]
  obtain ⟨O₁, hO₁, hO₁e⟩ := continuousOn_iff'.1 hg.isPiecewiseAffineOn.1 _ (hV₀.inter hV₁)
  have hx₀O : (x₀ : E) ∈ O ∩ O₁ := ⟨(hVO _).1 hy₀V,
    (hO₁e.subset ⟨by rw [mem_preimage, hgx₀]; exact ⟨hy₀V₀, hy₀V₁⟩, hbs x₀.2⟩).1⟩
  -- a simplex at the first boundary on which the map is affine
  have := hW.1.to_subtype
  obtain ⟨S, hS, hsub, -, haff⟩ := EquivariantSphere.exists_subdivision_affineOn hW.1
    (fun t : W.faces ↦ t.1) (fun _ ↦ g) fun t ↦ by
      have ht := W.convexHull_subset_space t.2
      refine ⟨hg.isPiecewiseAffineOn.1.mono ht, fun z hz ↦ ?_⟩
      obtain ⟨U, hU, h⟩ := hg.isPiecewiseAffineOn.2 z (ht hz)
      exact ⟨U, nhdsWithin_mono z ht hU, h⟩
  have hid : ∀ X : Set E, IsPiecewiseAffineOn id X := fun X ↦ ⟨continuousOn_id, fun x _ ↦
    ⟨univ, univ_mem, {ContinuousAffineMap.id ℝ E}, finite_singleton _, fun y _ ↦ ⟨_, rfl, rfl⟩⟩⟩
  have hSm : S.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hS (f := id)
      ⟨hid _, hsub.space_eq ▸ bijOn_id _⟩
  have hSb := space_boundary_of_subdivision (m := 3) hW hSm hsub
  obtain ⟨s₁, ⟨-, t, ht, hs₁t, htc, hfree₁⟩, hxs₁⟩ :=
    mem_space_iff.1 (hSb.symm ▸ x₀.2 : (x₀ : E) ∈ (S.boundary 4).space)
  have htb : t ∈ (S.boundary 4).faces := ⟨ht, t, ht, subset_rfl, htc, hfree₁⟩
  obtain ⟨y₁, hy₁O, hy₁⟩ := closure_nonempty_iff.1 ⟨_, LineField.mem_closure_inter_openFace
    (S.nonempty_of_mem_faces ht) (convexHull_mono (Finset.coe_subset.2 hs₁t) hxs₁) (hO.inter hO₁)
    hx₀O⟩
  obtain ⟨w, ⟨hw, htw, hwc⟩, huniq⟩ := hfree₁
  obtain ⟨U, hU, hy₁U, hUw⟩ := exists_nhds_free (m := 3) hSm ht htc hy₁ htw
    fun r hr htr hrc ↦ huniq r ⟨hr, htr, hrc⟩
  obtain ⟨a, u, p, c, -, hu, hau, hpu, hpau, -, hc0, hc, hpO, -⟩ :=
    exists_affine_boundary_simplex hW oW (G := id) (hid _) ((hO.inter hO₁).inter hU)
      ⟨y₁, hSb ▸ (S.boundary 4).convexHull_subset_space htb (openFace_subset t hy₁), hy₁O, hy₁U⟩
  have hpW : ∀ i, p i ∈ W.space := fun i ↦ by
    have hau' : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by_contra fun h ↦ by
      rw [oW.toFun_eq_zero _ h] at hau
      exact zero_ne_one hau
    exact W.convexHull_subset_space hau'.2 (by simpa using hpau i)
  have hpO' : ∀ i, p i ∈ (O ∩ O₁) ∩ U := fun i ↦ hpO (subset_convexHull ℝ _ (mem_range_self i))
  have hpw : ∀ i, p i ∈ convexHull ℝ (w : Set E) := fun i ↦
    hUw ⟨hsub.space_eq ▸ hpW i, (hpO' i).2⟩
  obtain ⟨t', ht', hwt'⟩ := hsub.exists_face w hw
  obtain ⟨f, hf⟩ := haff ⟨t', ht'⟩ w hw (convexHull_min hwt' (convex_convexHull ℝ _))
  have haffp := affineOn_of_eqOn (convex_convexHull ℝ _) hpw hf
  have hpV : ∀ i, g (p i) ∈ V₀ ∩ V₁ := fun i ↦ (hO₁e.superset ⟨(hpO' i).1.2, hpW i⟩).1
  have hqw : ∀ i, g (p i) ∈ convexHull ℝ (w₀ : Set F) := fun i ↦
    hV₀w ⟨hg.bijOn.mapsTo (hpW i), (hpV i).1⟩
  have hqt : ∀ i : Fin 4, g (p i.succ) ∈ convexHull ℝ (t₀ : Set F) := fun i ↦ by
    have hb : p i.succ ∈ (W.boundary 4).space :=
      (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hpu i)
    exact hV₁t ⟨he ⟨_, hb⟩ ▸ (e ⟨_, hb⟩).2, (hpV i.succ).2⟩
  obtain ⟨c', hc'⟩ := exists_hasSignedVolume oW' hw₀ hw₀c (p := g ∘ p) hqw
  obtain ⟨a', u', hu', hur', hau', hrw'⟩ :=
    exists_positive_listing oW' ht₀b ht₀c hw₀ ht₀w₀ hw₀c
  have hpc : convexHull ℝ (range p) ⊆ W.space :=
    (convexHull_min (range_subset_iff.2 hpw) (convex_convexHull ℝ _)).trans
      (hsub.space_eq ▸ S.convexHull_subset_space hw)
  refine ⟨a, u, a', u', p, c, c', hu, hau, hu', hau', hpu, hpau 0, fun i ↦ hur'.symm ▸ hqt i,
    hrw'.symm ▸ hqw 0, hc0, hc, ?_, hc', hpO.trans (inter_subset_left.trans inter_subset_left),
    haffp⟩
  have h := hsign p c c' hpc haffp hc hc'
  rw [one_mul] at h
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right h hc0) fun h0 ↦ ?_
  exact hc'.ne_zero_iff.2 (affineIndependent_map (hc.ne_zero_iff.1 hc0.ne')
    (hg.bijOn.injOn.mono hpc) haffp) h0.symm

variable {oW : W.Orientation 4} {oW' : W'.Orientation 4}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {h : (W.boundary 4).space ≃ₜ M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {h' : (W'.boundary 4).space ≃ₜ M'}

/-- Every open part of the boundary has a value of a positive map which the restriction of an
orientation preserving bijection carries to a positive map. -/
theorem exists_positive_map (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (hs : oW.IsBoundarySmoothing h o) (hs' : oW'.IsBoundarySmoothing h' o')
    (hg : IsPiecewiseAffineBijOn g W.space W'.space) (hsign : HasSign oW oW' g W.space 1)
    (e : (W.boundary 4).space ≃ₜ (W'.boundary 4).space) (he : ∀ x, (e x : F) = g x)
    {O : Set E} (hO : IsOpen O) (hne : ((W.boundary 4).space ∩ O).Nonempty) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ∃ v ∈ openCoords,
      ContinuousOn φ openCoords ∧ InjOn φ openCoords ∧
        (∃ x : (W.boundary 4).space, (x : E) ∈ O ∧ φ v = h x) ∧ o.HasLocalSign φ v 1 ∧
          o'.HasLocalSign (h.symm.trans (e.trans h') ∘ φ) v 1 := by
  classical
  obtain ⟨a, u, a', u', p, c, c', hu, hau, hu', hau', hpu, hp0, hqu, hq0, hc0, hc, hc'0, hc', hpO,
    haff⟩ := exists_positive_pair hW hW' oW oW' hg hsign hO hne
  obtain ⟨a₀, L, hL, hLs, hpe⟩ := exists_coordsChange (u := Fin.cons a u)
    (hasSignedVolume_self hau) one_pos hc hc0 hp0 (by simpa using hpu)
  obtain ⟨a₁, L', hL', hLs', hqe⟩ := exists_coordsChange (u := Fin.cons a' u')
    (hasSignedVolume_self hau') one_pos hc' hc'0 hq0 (by simpa using hqu)
  simp only [Fin.cons_succ] at hpe hqe
  set k : Fin 4 → E := fun i ↦ p i.succ
  have hk : AffineIndependent ℝ k :=
    (hc.ne_zero_iff.1 hc0.ne').comp_embedding ⟨Fin.succ, Fin.succ_injective _⟩
  set cw : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun v => Fin.cons (1 - ∑ i, v i) fun i => v i
  have hcw : ∀ v, ∑ j, cw v j = 1 := fun v => by simp [cw, Fin.sum_univ_succ]
  have hcw0 : ∀ v ∈ openCoords, cw v ∈ _root_.stdSimplex ℝ (Fin 4) := fun v hv =>
    ⟨Fin.cases (by simpa [cw] using hv.2.le) fun i => by simpa [cw] using (hv.1 i).le, hcw v⟩
  have hin : ∀ v ∈ openCoords, simplexPoint k v ∈ convexHull ℝ (range u) := fun v hv => by
    rw [simplexPoint_eq_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hcw0 v hv).1 j) (hcw v) fun j _ => hpu j
  have hgk : ∀ v ∈ openCoords,
      simplexPoint (fun i : Fin 4 ↦ (g ∘ p) i.succ) v = g (simplexPoint k v) := fun v hv => by
    rw [simplexPoint_eq_sum, simplexPoint_eq_sum]
    have := haff (Fin.cons 0 (cw v))
      ⟨Fin.cases le_rfl (hcw0 v hv).1, by rw [Fin.sum_univ_succ]; simpa using hcw v⟩
    simpa [Fin.sum_univ_succ (n := 4), cw, k] using this.symm
  have hbd : ∀ v ∈ openCoords, simplexPoint k v ∈ (W.boundary 4).space := fun v hv =>
    (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hin v hv)
  -- both smoothings read on the small facet
  set v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  have hv₀ : v₀ ∈ openCoords := ⟨fun i => by norm_num [v₀], by norm_num [v₀, Fin.sum_univ_three]⟩
  let x : (W.boundary 4).space := ⟨_, hbd v₀ hv₀⟩
  let φ : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if hv : simplexPoint k v ∈ (W.boundary 4).space then h ⟨_, hv⟩ else h x
  have hφ : ∀ v (hv : v ∈ openCoords), φ v = h ⟨simplexPoint k v, hbd v hv⟩ := fun v hv =>
    dif_pos (hbd v hv)
  have hφc : ContinuousOn φ openCoords := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h.continuous.comp (Continuous.subtype_mk ((continuous_iff_continuousAt.2 fun v =>
      (Geometry.SimplicialComplex.Orientation.hasStrictFDerivAt_simplexPoint k v).continuousAt
      ).comp continuous_subtype_val) fun v : openCoords => hbd v v.2)).congr fun v => ?_
    exact (hφ v v.2).symm
  have hφi : InjOn φ openCoords := fun v hv w hw hvw => by
    rw [hφ v hv, hφ w hw] at hvw
    have hvw' : simplexPoint k v = simplexPoint k w := congrArg Subtype.val (h.injective hvw)
    rw [simplexPoint_eq_sum, simplexPoint_eq_sum] at hvw'
    have := weights_eq hk ((hcw v).trans (hcw w).symm) hvw'
    ext i
    simpa [cw] using congrFun this i.succ
  have hev : ∀ᶠ v in 𝓝 v₀, v ∈ openCoords := isOpen_openCoords.mem_nhds hv₀
  refine ⟨φ, v₀, hv₀, hφc, hφi, ⟨x, hpO (convexHull_mono (range_comp_subset_range Fin.succ p) ?_),
    hφ v₀ hv₀⟩, ?_, ?_⟩
  · show simplexPoint k v₀ ∈ convexHull ℝ (range k)
    rw [simplexPoint_eq_sum]
    exact combination_mem_convexHull (hcw0 v₀ hv₀) k
  · refine hasLocalSign_of_isBoundarySmoothing hs hu hau (a₀ := a₀) hL ?_ ?_
    · refine ((isOpenMap_add_left _).comp (L.isOpenMap hLs)).nhds_le v₀ ?_
      rw [Filter.mem_map]
      exact hev.mono fun v hv => by simpa [← hpe] using hin v hv
    · filter_upwards [hev] with v hv y hy
      rw [hφ v hv]
      exact congrArg h (Subtype.ext ((hpe v).trans hy.symm))
  · refine hasLocalSign_of_isBoundarySmoothing hs' hu' hau' (a₀ := a₁) hL' ?_ ?_
    · refine ((isOpenMap_add_left _).comp (L'.isOpenMap hLs')).nhds_le v₀ ?_
      rw [Filter.mem_map]
      refine hev.mono fun v hv => ?_
      show simplexPoint u' (a₁ + L' v) ∈ convexHull ℝ (range u')
      rw [← hqe, simplexPoint_eq_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => (hcw0 v hv).1 j) (hcw v) fun j _ => hqu j
    · filter_upwards [hev] with v hv y hy
      show h' (e (h.symm (φ v))) = h' y
      rw [hφ v hv, h.symm_apply_apply]
      exact congrArg h' (Subtype.ext ((he _).trans
        ((hgk v hv).symm.trans ((hqe v).trans hy.symm))))

/-- **Smoothed boundaries of PL homeomorphic oriented 4-manifolds.**  The restriction of an
orientation preserving piecewise affine bijection preserves the orientations of the smoothings. -/
theorem homeomorphPreserves_of_hasSign (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (hs : oW.IsBoundarySmoothing h o) (hs' : oW'.IsBoundarySmoothing h' o')
    (hg : IsPiecewiseAffineBijOn g W.space W'.space) (hsign : HasSign oW oW' g W.space 1)
    (e : (W.boundary 4).space ≃ₜ (W'.boundary 4).space) (he : ∀ x, (e x : F) = g x) :
    o.HomeomorphPreserves o' (h.symm.trans (e.trans h')) := by
  refine homeomorphPreserves_of_positive isOpen_openCoords fun N hN ⟨m, hmN⟩ => ?_
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hN.preimage h.continuous)
  obtain ⟨φ, v, hv, hc, hi, ⟨x, hxO, hx⟩, h12⟩ := exists_positive_map hW hW' hs hs' hg hsign e he
    hO ⟨h.symm m, (h.symm m).2, hOe.superset (by simpa using hmN)⟩
  exact ⟨φ, v, hv, hc, hi, hx ▸ hOe.subset hxO, h12⟩

end FurtherTheorems.ShadowExistence
