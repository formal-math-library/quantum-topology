/-
A special polyhedron has one thickening to a 3-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Labels
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereFaces
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension

/-!
# Uniqueness of thickenings of special polyhedra

Let special polyhedra lie inside two triangulated 3-manifolds, off the boundary, and correspond by
a piecewise affine bijection.  After subdivisions that bijection is a vertex isomorphism of full
subcomplexes, their singular sets are full, and so their thickenings match: there is a piecewise
affine bijection of compact neighbourhoods that carries one polyhedron onto the other.

## Main results

* `Canon.GluingSpines.exists_thickening_blocks`: the bijection, with the triangulations.
* `Canon.GluingSpines.exists_thickening_bijection`: the compact neighbourhoods.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends

namespace Canon.GluingSpines

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {L' : SimplicialComplex ℝ F} {φ : E → F}
  {c : Finset E → E} {c' : Finset F → F}

omit [DecidableEq E] in
/-- An affine map injective on the vertices carries an open face onto that of the images. -/
theorem apply_mem_openFace_image {s : Finset E} (g : E →ᴬ[ℝ] F) (hg : InjOn g s) {x : E}
    (hx : x ∈ openFace s) : g x ∈ openFace (s.image g) := by
  obtain ⟨w, hpos, hsum, rfl⟩ := hx
  classical
  have hinv : ∀ y ∈ s, Function.invFunOn g (s : Set E) (g y) = y := fun y hy ↦
    hg.leftInvOn_invFunOn hy
  refine ⟨fun z ↦ w (Function.invFunOn g (s : Set E) z), fun z hz ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    simpa only [hinv y hy] using hpos y hy
  · rw [Finset.sum_image hg]
    exact (Finset.sum_congr rfl fun y hy ↦ by simp only [hinv y hy]).trans hsum
  · rw [Finset.sum_image hg]
    refine (Finset.sum_congr rfl (g := fun y ↦ w y • g.contLinear y + w y • g 0)
      fun y hy ↦ ?_).trans ?_
    · simp only [hinv y hy, ← smul_add]
      exact congrArg (w y • ·) (congrFun g.decomp y)
    · rw [g.decomp]
      simp only [Pi.add_apply, Function.const_apply, map_sum, map_smul, Finset.sum_add_distrib,
        ← Finset.sum_smul, hsum, one_smul, map_zero, zero_add]

/-- Corresponding centres give a vertex isomorphism of derived subdivisions. -/
theorem IsVertexIso.derived (h : IsVertexIso φ L L') (hc : IsCentreMap L c)
    (hc' : IsCentreMap L' c') (hcc : ∀ s ∈ L.faces, c' (s.image φ) = φ (c s)) :
    IsVertexIso φ (Canon.Ends.derived L c hc) (Canon.Ends.derived L' c' hc') := by
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (singleton_mem_derived (hc := hc)).1 hx
    obtain ⟨t, ht, rfl⟩ := (singleton_mem_derived (hc := hc)).1 hy
    rw [← hcc s hs, ← hcc t ht] at hxy
    rw [h.image_injOn hs ht (hc'.injOn (h.image_mem hs) (h.image_mem ht) hxy)]
  ext x
  simp only [mem_derived, mem_image]
  constructor
  · rintro ⟨D, hD, hne, rfl⟩
    have hpre : ∀ d ∈ D, ∃ s ∈ L.faces, s.image φ = d := fun d hd ↦ h.faces_eq.subset (hD.1 d hd)
    choose! pre hpre hpre' using hpre
    refine ⟨(D.image pre).image c, ⟨D.image pre, ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩,
      hne.image _, rfl⟩, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
      exact hpre d hd
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
      rw [← h.image_subset_iff (hpre d hd) (hpre e he),
        ← h.image_subset_iff (hpre e he) (hpre d hd), hpre' d hd, hpre' e he]
      exact hD.2 d hd e he
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun d hd ↦ by
        simp only [Function.comp_apply]
        rw [← hcc _ (hpre d hd), hpre' d hd]
  · rintro ⟨_, ⟨C, hC, hne, rfl⟩, rfl⟩
    refine ⟨C.image (Finset.image φ), ⟨fun d hd ↦ ?_, fun d hd e he ↦ ?_⟩, hne.image _, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
      exact h.image_mem (hC.1 s hs)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
      exact (hC.2 s hs t ht).imp Finset.image_subset_image Finset.image_subset_image
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun s hs ↦ hcc s (hC.1 s hs)

/-- A derived subdivision has a full singular set in a special full subcomplex. -/
theorem isFullSingular_restrict_derived [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {A : Set E} (hK : K.faces.Finite) (hc : IsCentreMap K c) (hA : fullSet K A = A)
    (hspec : IsSpecialPolyhedron A) :
    ∃ hfin : (restrict (Canon.Ends.derived K c hc) A).faces.Finite, IsFullSingular hfin := by
  have hr : (restrict K A).faces.Finite := hK.subset fun s hs ↦ hs.1
  have hs : IsSimpleSpine (restrict K A).space := by
    rw [space_restrict, hA]
    exact hspec.1
  have h := isFullSingular_derived hr hs (isCentreMap_restrict hc)
  have heq : restrict (Canon.Ends.derived K c hc) A =
      Canon.Ends.derived (restrict K A) c (isCentreMap_restrict hc) :=
    SimplicialComplex.ext (faces_restrict_derived hc hA)
  exact heq.symm ▸ ⟨finite_derived hr, h⟩

section Thickening

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
  {K' : SimplicialComplex ℝ F} (hK : K.faces.Finite) (hK' : K'.faces.Finite)
  (hL : L.faces.Finite) (hL' : L'.faces.Finite) (hLK : L.space ⊆ K.space)
  (hL'K' : L'.space ⊆ K'.space) (hspec : IsSpecialPolyhedron L.space)
  (hspec' : IsSpecialPolyhedron L'.space)
  (hchart : ∀ x ∈ L.space, ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U ∧ x ∉ plBoundary 3 K.space)
  (hchart' : ∀ x ∈ L'.space,
    ∃ U f, IsPLChartOn 3 K'.space U f ∧ x ∈ U ∧ x ∉ plBoundary 3 K'.space)
  (hφ : IsPiecewiseAffineBijOn φ L.space L'.space)

include hK hK' hL hL' hLK hL'K' hspec hspec' hchart hchart' hφ

/-- A piecewise affine bijection of special polyhedra in the interiors of 3-manifolds gives one of
the neighbourhoods that their blocks form in suitable triangulations. -/
theorem exists_thickening_blocks : ∃ (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ F)
    (e : Finset E → E) (e' : Finset F → F) (g : E → F), T.faces.Finite ∧ T'.faces.Finite ∧
      T.space = K.space ∧ T'.space = K'.space ∧ IsCentreMap T e ∧ IsCentreMap T' e' ∧
      fullSet T L.space = L.space ∧ fullSet T' L'.space = L'.space ∧
      IsPiecewiseAffineBijOn g (⋃ i : BlockIndex T L.space, chainSet T e i.1)
        (⋃ i : BlockIndex T' L'.space, chainSet T' e' i.1) ∧ g '' L.space = L'.space := by
  -- the polyhedra as full subcomplexes
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ := exists_subdivision_restrict hK hL hLK
  obtain ⟨K₀', hK₀', hsub₀', hfull₀', -⟩ := exists_subdivision_restrict hK' hL' hL'K'
  set A := L.space
  set A' := L'.space
  have hr₀ : (restrict K₀ A).faces.Finite := hK₀.subset fun s hs ↦ hs.1
  have hr₀' : (restrict K₀' A').faces.Finite := hK₀'.subset fun s hs ↦ hs.1
  obtain ⟨L₁, M₁, hL₁, hM₁, hsubL, hsubM, hfaces, haff⟩ := exists_common_subdivisions hr₀ hr₀'
    (show IsPiecewiseAffineBijOn φ (restrict K₀ A).space (restrict K₀' A').space by
      rwa [space_restrict, space_restrict, hfull₀, hfull₀'])
  obtain ⟨K₁, hK₁, hsub₁, hres₁, hfull₁⟩ := exists_extension hK₀ hfull₀ hL₁ hsubL
  obtain ⟨K₁', hK₁', hsub₁', hres₁', hfull₁'⟩ := exists_extension hK₀' hfull₀' hM₁ hsubM
  have hins : ∀ {s}, s ∈ (restrict K₁ A).faces → convexHull ℝ (s : Set E) ⊆ A := fun hs ↦
    ((restrict K₁ A).convexHull_subset_space hs).trans hfull₁.subset
  have hiso : IsVertexIso φ (restrict K₁ A) (restrict K₁' A') := by
    refine ⟨fun x hx y hy h ↦ hφ.bijOn.injOn (hins hx (subset_convexHull ℝ _ (by simp)))
      (hins hy (subset_convexHull ℝ _ (by simp))) h, ?_⟩
    rw [hres₁', hfaces, hres₁]
  -- corresponding centres
  classical
  obtain ⟨c, hc⟩ := exists_isCentreMap K₁
  obtain ⟨d, hd⟩ := exists_isCentreMap K₁'
  let c' : Finset F → F := fun t ↦
    if h : t ∈ Finset.image φ '' (restrict K₁ A).faces then φ (c h.choose) else d t
  have hcc : ∀ s ∈ (restrict K₁ A).faces, c' (s.image φ) = φ (c s) := fun s hs ↦ by
    have h : s.image φ ∈ Finset.image φ '' (restrict K₁ A).faces := ⟨s, hs, rfl⟩
    simp only [c', dif_pos h]
    rw [hiso.image_injOn h.choose_spec.1 hs h.choose_spec.2]
  have hc' : IsCentreMap K₁' c' := fun t ht ↦ by
    by_cases h : t ∈ Finset.image φ '' (restrict K₁ A).faces
    · obtain ⟨s, hs, rfl⟩ := h
      rw [hcc s hs]
      obtain ⟨g, hg⟩ := haff s (hres₁ ▸ hs)
      have hgs : EqOn φ g s := hg.mono (subset_convexHull ℝ _)
      rw [Finset.image_congr hgs, hg (openFace_subset_convexHull s (hc s hs.1))]
      exact apply_mem_openFace_image g
        ((hφ.bijOn.injOn.mono ((subset_convexHull ℝ _).trans (hins hs))).congr hgs) (hc s hs.1)
    · simp only [c', dif_neg h]
      exact hd t ht
  -- the derived subdivisions
  set K₂ := Canon.Ends.derived K₁ c hc with hK₂
  set K₂' := Canon.Ends.derived K₁' c' hc' with hK₂'
  have hfull₂ : fullSet K₂ A = A := fullSet_derived hc hfull₁
  have hfull₂' : fullSet K₂' A' = A' := fullSet_derived hc' hfull₁'
  have hiso₂ : IsVertexIso φ (restrict K₂ A) (restrict K₂' A') := by
    rw [SimplicialComplex.ext (faces_restrict_derived hc hfull₁),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull₁')]
    exact hiso.derived _ _ hcc
  have hsp : IsSpecialPolyhedron (restrict K₂ A).space := by
    rwa [space_restrict, hfull₂]
  have hsp' : IsSpecialPolyhedron (restrict K₂' A').space := by
    rwa [space_restrict, hfull₂']
  obtain ⟨hfin, hfs⟩ := isFullSingular_restrict_derived hK₁ hc hfull₁ hspec
  obtain ⟨hfin', hfs'⟩ := isFullSingular_restrict_derived hK₁' hc' hfull₁' hspec'
  have hspace : K₂.space = K.space :=
    ((isSubdivision_derived hc).space_eq.trans hsub₁.space_eq).trans hsub₀.space_eq
  have hspace' : K₂'.space = K'.space :=
    ((isSubdivision_derived hc').space_eq.trans hsub₁'.space_eq).trans hsub₀'.space_eq
  obtain ⟨e, he⟩ := exists_isCentreMap K₂
  obtain ⟨e', he'⟩ := exists_isCentreMap K₂'
  have hT : IsThickened K₂ e A := isThickened_of_charts (finite_derived hK₁)
    (isSpineComplex_of_isSimpleSpine hfin hsp.1) hfull₂ he
    fun x hx _ ↦ hspace.symm ▸ hchart x hx
  have hT' : IsThickened K₂' e' A' := isThickened_of_charts (finite_derived hK₁')
    (isSpineComplex_of_isSimpleSpine hfin' hsp'.1) hfull₂' he'
    fun x hx _ ↦ hspace'.symm ▸ hchart' x hx
  obtain ⟨g, hg, himg, -⟩ :=
    hT.exists_neighbourhoodBijection hT' hiso₂ he he' hfs hfs' hsp hsp'
  exact ⟨K₂, K₂', e, e', g, hT.finite, hT'.finite, hspace, hspace', he, he', hfull₂, hfull₂', hg,
    himg⟩

/-- **A special polyhedron has one thickening.**  A piecewise affine bijection of special
polyhedra in the interiors of 3-manifolds gives one of compact neighbourhoods. -/
theorem exists_thickening_bijection : ∃ g N N', IsPiecewiseAffineBijOn g N N' ∧ IsCompact N ∧
    IsCompact N' ∧ N ⊆ K.space ∧ N' ⊆ K'.space ∧ (∀ x ∈ L.space, N ∈ 𝓝[K.space] x) ∧
      (∀ y ∈ L'.space, N' ∈ 𝓝[K'.space] y) ∧ g '' L.space = L'.space := by
  obtain ⟨T, T', e, e', g, hT, hT', hs, hs', he, he', hf, hf', hg, himg⟩ :=
    exists_thickening_blocks hK hK' hL hL' hLK hL'K' hspec hspec' hchart hchart' hφ
  have := finite_blockIndex (A := L.space) hT
  have := finite_blockIndex (A := L'.space) hT'
  refine ⟨g, _, _, hg, ?_, ?_, ?_, ?_, ?_, ?_, himg⟩
  · exact isCompact_iUnion fun _ ↦ isCompact_chainSet hT
  · exact isCompact_iUnion fun _ ↦ isCompact_chainSet hT'
  · exact hs ▸ iUnion_subset fun i ↦ chainSet_subset_space he
  · exact hs' ▸ iUnion_subset fun i ↦ chainSet_subset_space he'
  · exact fun x hx ↦ hs ▸ iUnion_blocks_mem_nhdsWithin hT he (hf.symm ▸ hx)
  · exact fun x hx ↦ hs' ▸ iUnion_blocks_mem_nhdsWithin hT' he' (hf'.symm ▸ hx)

end Thickening

end Canon.GluingSpines
