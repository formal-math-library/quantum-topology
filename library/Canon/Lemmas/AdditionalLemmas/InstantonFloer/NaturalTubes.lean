import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.StraightTube
import Canon.Lemmas.InstantonFloer.SphereSlice

/-!
# The choices of the functor `♮`, put together

`NaturalData` asks for a disc at the base point of every based link and for tubes along the curve of
every cobordism of based links.  Here the tubes of one cobordism are a tube along the arc and a tube
round the closed components (`AdditionalLemmas.IsArcTube`, `AdditionalLemmas.IsCircleTube`), and the two are
shown to give the smooth surface and the curve that `♮` produces.

## Main results

* `AdditionalLemmas.isSmoothSubmanifold_tubes`, `preimage_incl_tubes`, `isCobordismCurve_tubes`: the
  surface with the tori, and the band of the radii.
* `AdditionalLemmas.nonempty_naturalData`: if every arc and every family of closed components has its
  tube, then the choices exist.
-/

open Set Topology InstantonFloer
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- A subset of the unit disc that is symmetric in the real axis. -/
def IsSymmetric (K : Set ℂ) : Prop :=
  ∀ z ∈ K, ‖z‖ ≤ 1 ∧ starRingEnd ℂ z ∈ K

/-- The unit circle is symmetric in the real axis. -/
theorem isSymmetric_sphere : IsSymmetric (Metric.sphere 0 1) := fun z hz =>
  ⟨(mem_sphere_zero_iff_norm.1 hz).le, by simpa using hz⟩

/-- The radius `[0, 1]` is symmetric in the real axis. -/
theorem isSymmetric_radius : IsSymmetric (Complex.ofReal '' Icc 0 1) := by
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨?_, r, hr, (Complex.conj_ofReal r).symm⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact hr.2

/-- A bundle of planes over a compact space takes a compact set that is symmetric in the real axis
to a compact set. -/
theorem isCompact_image_of_isPlaneBundle {C W : Type} [TopologicalSpace C] [CompactSpace C]
    [T2Space C] [TopologicalSpace W] {D : C × ℂ → W} (hD : IsPlaneBundle D) {K : Set ℂ}
    (hK : IsCompact K) (hK' : IsSymmetric K) : IsCompact (D '' (univ ×ˢ K)) := by
  choose U hU E hE h using hD.2
  have hV : ∀ x, ∃ V ∈ 𝓝 x, V ⊆ U x ∧ IsCompact V := fun x => by
    obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds (hU x)
    exact ⟨V, hV, hVU, hVc⟩
  choose V hV hVU hVc using hV
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  have key : ∀ x, IsCompact (D '' (V x ×ˢ K)) := fun x => by
    have h1 : IsCompact ((↑) ⁻¹' V x : Set (U x)) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 (hVU x)]
      exact hVc x
    have h2 : D '' (V x ×ˢ K) = E x '' (((↑) ⁻¹' V x : Set (U x)) ×ˢ K) := by
      ext w
      constructor
      · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
        rcases h x ⟨y, hVU x hy⟩ with h3 | h3
        · exact ⟨(⟨y, hVU x hy⟩, z), ⟨hy, hz⟩, h3 z⟩
        · exact ⟨(⟨y, hVU x hy⟩, starRingEnd ℂ z), ⟨hy, (hK' z hz).2⟩,
            by rw [h3, Complex.conj_conj]⟩
      · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
        rcases h x y with h3 | h3
        · exact ⟨(y, z), ⟨hy, hz⟩, (h3 z).symm⟩
        · exact ⟨(y, starRingEnd ℂ z), ⟨hy, (hK' z hz).2⟩, (h3 z).symm⟩
    rw [h2]
    exact (h1.prod hK).image (hE x).continuous
  have h3 : (univ : Set C) ×ˢ K = ⋃ x ∈ t, V x ×ˢ K := by
    rw [← iUnion₂_prod_const, ht, top_eq_univ]
  rw [h3, image_iUnion₂]
  exact t.isCompact_biUnion fun x _ => key x

/-- The map `D` is a tube of discs normal to the surface along the arc, with the real axes in the
direction of the normal field.  It ends in the discs `d₁` and `d₀`, the latter perhaps reflected in
its real axis, meets the boundary over the end points of the arc only, and is in straight
position. -/
structure IsArcTube {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) (d₁ : ℂ → X₁.Y)
    (d₀ : ℂ → X₀.Y) (D : unitInterval × ℂ → c.W) : Prop where
  isEmbedding : IsEmbedding D
  apply_zero : ∀ t, D (t, 0) = c.arc t
  preimage_surface : ∀ t, (fun z => D (t, z)) ⁻¹' c.surface = {0}
  mfderiv_one : ∀ t, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (t, z)) 0 (1 : ℂ) = c.normal t
  isNormalVector : ∀ t, ∀ z : ℂ, z ≠ 0 → IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.arc t)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (t, z)) 0 z)
  apply_bottom : ∀ z, ‖z‖ ≤ 1 → D (0, z) = c.incl (.inl (d₁ z))
  apply_top : (∀ z, ‖z‖ ≤ 1 → D (1, z) = c.incl (.inr (d₀ z))) ∨
    ∀ z, ‖z‖ ≤ 1 → D (1, z) = c.incl (.inr (d₀ (starRingEnd ℂ z)))
  notMem_range_incl : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ z, ‖z‖ ≤ 1 →
    D (t, z) ∉ range c.incl
  isStraightTube : IsStraightTube c.surface (D '' (univ ×ˢ Metric.sphere 0 1))
    (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)))

/-- The map `D` is a bundle of discs normal to the surface round the closed components, with the
real axes in the direction of the normal field, and is in straight position. -/
structure IsCircleTube {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀)
    (D : c.circles × ℂ → c.W) : Prop where
  isPlaneBundle : IsPlaneBundle D
  apply_zero : ∀ x : c.circles, D (x, 0) = x
  preimage_surface : ∀ x, (fun z => D (x, z)) ⁻¹' c.surface = {0}
  mfderiv_one : ∀ x, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (x, z)) 0 (1 : ℂ) = c.circleNormal x
  isNormalVector : ∀ x : c.circles, ∀ z : ℂ, z ≠ 0 →
    IsNormalVector (𝓡∂ (3 + 1)) c.surface (x : c.W)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (x, z)) 0 z)
  isStraightTube : IsStraightTube c.surface (D '' (univ ×ˢ Metric.sphere 0 1))
    (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)))

section Tubes

variable {X₁ X₀ : BasedLink} {c : BasedLinkCobordism X₁ X₀} {d₁ : ℂ → X₁.Y} {d₀ : ℂ → X₀.Y}
  {D : unitInterval × ℂ → c.W} {D' : c.circles × ℂ → c.W}

/-- The tube starts in the disc of the first link. -/
theorem IsArcTube.image_bottom (hD : IsArcTube c d₁ d₀ D) {K : Set ℂ} (hK : IsSymmetric K) :
    D '' ({0} ×ˢ K) = c.incl '' (Sum.inl '' (d₁ '' K)) := by
  ext w
  constructor
  · rintro ⟨⟨t, z⟩, ⟨rfl, hz⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (hD.apply_bottom z (hK z hz).1).symm⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(0, z), ⟨rfl, hz⟩, hD.apply_bottom z (hK z hz).1⟩

/-- The tube ends in the disc of the second link. -/
theorem IsArcTube.image_top (hD : IsArcTube c d₁ d₀ D) {K : Set ℂ} (hK : IsSymmetric K) :
    D '' ({1} ×ˢ K) = c.incl '' (Sum.inr '' (d₀ '' K)) := by
  ext w
  rcases hD.apply_top with h | h
  · constructor
    · rintro ⟨⟨t, z⟩, ⟨rfl, hz⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (h z (hK z hz).1).symm⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(1, z), ⟨rfl, hz⟩, h z (hK z hz).1⟩
  · constructor
    · rintro ⟨⟨t, z⟩, ⟨rfl, hz⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨_, (hK z hz).2, rfl⟩, rfl⟩, (h z (hK z hz).1).symm⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1, starRingEnd ℂ z), ⟨rfl, (hK z hz).2⟩, ?_⟩
      rw [h _ (hK _ (hK z hz).2).1, Complex.conj_conj]

/-- The part of a tube over the end points of the arc lies in the boundary, and nothing else of it
does. -/
theorem IsArcTube.preimage_incl (hD : IsArcTube c d₁ d₀ D) {K : Set ℂ} (hK : IsSymmetric K) :
    c.incl ⁻¹' (D '' (univ ×ˢ K)) = Sum.inl '' (d₁ '' K) ∪ Sum.inr '' (d₀ '' K) := by
  have hi := c.isClosedEmbedding.injective
  ext x
  constructor
  · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, hx⟩
    rcases t.2.1.lt_or_eq with h0 | h0
    · rcases t.2.2.lt_or_eq with h1 | h1
      · exact absurd ⟨x, hx.symm⟩ (hD.notMem_range_incl t h0 h1 z (hK z hz).1)
      · obtain ⟨y, hy, hyx⟩ := (hD.image_top hK).subset ⟨(t, z), ⟨Subtype.ext h1, hz⟩, hx⟩
        exact .inr (hi hyx ▸ hy)
    · obtain ⟨y, hy, hyx⟩ := (hD.image_bottom hK).subset ⟨(t, z), ⟨Subtype.ext h0.symm, hz⟩, hx⟩
      exact .inl (hi hyx ▸ hy)
  · rintro (hx | hx)
    · exact image_mono (prod_mono_left (subset_univ _))
        ((hD.image_bottom hK).superset (mem_image_of_mem _ hx))
    · exact image_mono (prod_mono_left (subset_univ _))
        ((hD.image_top hK).superset (mem_image_of_mem _ hx))

/-- The unit circles and the radii of the two tubes together. -/
theorem isStraightTube_union (hD : IsArcTube c d₁ d₀ D) (hD' : IsCircleTube c D')
    (hd : Disjoint (range D') (range D ∪ range c.incl)) :
    (IsClosed (D '' (univ ×ˢ Metric.sphere 0 1) ∪ D' '' (univ ×ˢ Metric.sphere 0 1)) ∧
      IsClosed (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)) ∪
        D' '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)))) ∧
    IsStraightTube c.surface
      (D '' (univ ×ˢ Metric.sphere 0 1) ∪ D' '' (univ ×ˢ Metric.sphere 0 1))
      (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)) ∪
        D' '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) := by
  have : CompactSpace c.circles := isCompact_iff_compactSpace.1 c.isClosed_circles.isCompact
  have hI : IsCompact (Complex.ofReal '' Icc 0 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have h1 : IsClosed (D '' (univ ×ˢ Metric.sphere 0 1)) :=
    ((isCompact_univ.prod (isCompact_sphere 0 1)).image hD.isEmbedding.continuous).isClosed
  have h2 : IsClosed (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) :=
    ((isCompact_univ.prod hI).image hD.isEmbedding.continuous).isClosed
  have h3 : IsClosed (D' '' (univ ×ˢ Metric.sphere 0 1)) :=
    (isCompact_image_of_isPlaneBundle hD'.isPlaneBundle (isCompact_sphere 0 1)
      isSymmetric_sphere).isClosed
  have h4 : IsClosed (D' '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) :=
    (isCompact_image_of_isPlaneBundle hD'.isPlaneBundle hI isSymmetric_radius).isClosed
  refine ⟨⟨h1.union h3, h2.union h4⟩, hD.isStraightTube.union hD'.isStraightTube (h1.union h2)
    (h3.union h4) ?_⟩
  exact (hd.symm.mono_left subset_union_left).mono
    (union_subset (image_subset_range _ _) (image_subset_range _ _))
    (union_subset (image_subset_range _ _) (image_subset_range _ _))

/-- The surface together with the two tori is a smooth surface. -/
theorem isSmoothSubmanifold_tubes (hD : IsArcTube c d₁ d₀ D) (hD' : IsCircleTube c D')
    (hd : Disjoint (range D') (range D ∪ range c.incl)) :
    IsSmoothSubmanifold (𝓡∂ (3 + 1)) (c.surface ∪
      (D '' (univ ×ˢ Metric.sphere 0 1) ∪ D' '' (univ ×ˢ Metric.sphere 0 1))) := by
  obtain ⟨⟨hT, -⟩, h⟩ := isStraightTube_union hD hD' hd
  refine SphereSlice.isSmoothSubmanifold_union c.isSmoothSubmanifold ⟨hT, fun x hx => ?_⟩ h.disjoint
  obtain ⟨φ, hφ, hxφ, h1⟩ := h.exists_chart_circle hx
  refine ⟨φ, hφ, hxφ, fun y hy => (h1 y hy).trans ⟨fun h i hi => ?_, fun h => ⟨h 2 ?_, h 3 ?_⟩⟩⟩
  · fin_cases i
    · simp at hi
    · simp at hi
    · exact h.1
    · exact h.2
  · norm_num
  · norm_num

/-- On the two ends this surface is the link together with the unit circle of its disc. -/
theorem preimage_incl_tubes (hD : IsArcTube c d₁ d₀ D)
    (hd : Disjoint (range D') (range D ∪ range c.incl)) :
    c.incl ⁻¹' (c.surface ∪
      (D '' (univ ×ˢ Metric.sphere 0 1) ∪ D' '' (univ ×ˢ Metric.sphere 0 1))) =
      Sum.inl '' (X₁.link ∪ d₁ '' Metric.sphere 0 1) ∪
        Sum.inr '' (X₀.link ∪ d₀ '' Metric.sphere 0 1) := by
  have h1 : c.incl ⁻¹' (D' '' (univ ×ˢ Metric.sphere 0 1)) = ∅ :=
    eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.1 hd (image_subset_range _ _ hx) (.inr ⟨x, rfl⟩)
  rw [preimage_union, preimage_union, h1, union_empty, c.preimage_incl,
    hD.preimage_incl isSymmetric_sphere, image_union, image_union]
  exact union_union_union_comm _ _ _ _

/-- The radii form the curve of a cobordism of links with a curve. -/
theorem isCobordismCurve_tubes (hD : IsArcTube c d₁ d₀ D) (hD' : IsCircleTube c D')
    (hd : Disjoint (range D') (range D ∪ range c.incl)) :
    IsCobordismCurve c.incl (c.surface ∪
      (D '' (univ ×ˢ Metric.sphere 0 1) ∪ D' '' (univ ×ˢ Metric.sphere 0 1)))
      (d₁ '' (Complex.ofReal '' Icc 0 1)) (d₀ '' (Complex.ofReal '' Icc 0 1))
      (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)) ∪
        D' '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) := by
  obtain ⟨⟨hT, hR⟩, h⟩ := isStraightTube_union hD hD' hd
  have hS := c.isSmoothSubmanifold.1
  refine ⟨hR, fun x hx => ?_, ?_, ∅, fun x hx => .inr ⟨by simp, ?_⟩⟩
  · exact h.exists_chart_radius hx.1 (fun h => hx.2 (.inl h)) fun h => hx.2 (.inr h)
  · have h1 : c.incl ⁻¹' (D' '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) = ∅ :=
      eq_empty_of_forall_notMem fun x hx =>
        disjoint_left.1 hd (image_subset_range _ _ hx) (.inr ⟨x, rfl⟩)
    rw [preimage_union, h1, union_empty, hD.preimage_incl isSymmetric_radius]
  · rcases hx.2 with hxS | hxT
    · obtain ⟨φ, hφ, hxφ, h1⟩ := h.exists_chart_foot ⟨hx.1, hxS⟩
      refine ⟨φ.restr _, restr_mem_maximalAtlas _ hφ hT.isOpen_compl, ?_, fun y hy => ?_⟩
      · rw [OpenPartialHomeomorph.restr_source, hT.isOpen_compl.interior_eq]
        exact ⟨hxφ, disjoint_left.1 h.disjoint hxS⟩
      · rw [OpenPartialHomeomorph.restr_source, hT.isOpen_compl.interior_eq] at hy
        exact ⟨(or_iff_left hy.2).trans (h1 y hy.1).1, (h1 y hy.1).2⟩
    · obtain ⟨φ, hφ, hxφ, h1⟩ := h.exists_chart_corner ⟨hx.1, hxT⟩
      refine ⟨φ.restr _, restr_mem_maximalAtlas _ hφ hS.isOpen_compl, ?_, fun y hy => ?_⟩
      · rw [OpenPartialHomeomorph.restr_source, hS.isOpen_compl.interior_eq]
        exact ⟨hxφ, disjoint_right.1 h.disjoint hxT⟩
      · rw [OpenPartialHomeomorph.restr_source, hS.isOpen_compl.interior_eq] at hy
        exact ⟨(or_iff_right hy.2).trans (h1 y hy.1).1, (h1 y hy.1).2⟩

end Tubes

/-- If every arc has a tube between the discs chosen for its ends, inside a given neighbourhood of
the arc and the boundary, and every family of closed components has a tube that misses a given
closed set, then the choices of `♮` exist. -/
theorem nonempty_naturalData (d : ∀ X : BasedLink, ℂ → X.Y) (hd : ∀ X, IsNaturalDisc X (d X))
    (hd' : ∀ X, IsSmoothLink (X.link ∪ d X '' Metric.sphere 0 1) ∧
      IsLinkCurve (X.link ∪ d X '' Metric.sphere 0 1) (d X '' (Complex.ofReal '' Icc 0 1)))
    (hA : ∀ {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) (U : Set c.W), IsOpen U →
      range c.arc ∪ range c.incl ⊆ U → ∃ D, range D ⊆ U ∧ IsArcTube c (d X₁) (d X₀) D)
    (hC : ∀ {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) (A : Set c.W), IsClosed A →
      Disjoint c.circles A → ∃ D, Disjoint (range D) A ∧ IsCircleTube c D) :
    Nonempty NaturalData := by
  have hD : ∀ {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀), ∃ D D',
      IsArcTube c (d X₁) (d X₀) D ∧ IsCircleTube c D' ∧
      Disjoint (range D') (range D ∪ range c.incl) := by
    intro X₁ X₀ c
    have h1 : Disjoint (range c.arc ∪ range c.incl) c.circles := c.disjoint_circles.symm
    have h2 : IsClosed (range c.arc ∪ range c.incl) :=
      (isCompact_range c.arc.continuous).isClosed.union c.isClosedEmbedding.isClosed_range
    obtain ⟨U, V, hU, hV, hAU, hCV, hUV⟩ := normal_separation h2 c.isClosed_circles h1
    obtain ⟨D, hDU, hD⟩ := hA c U hU hAU
    obtain ⟨D', hDV, hD'⟩ := hC c Vᶜ hV.isClosed_compl
      (disjoint_left.2 fun x hx hx' => hx' (hCV hx))
    refine ⟨D, D', hD, hD', hDV.mono_right ?_⟩
    exact (union_subset hDU (subset_union_right.trans hAU)).trans
      fun x hx hxV => disjoint_left.1 hUV hx hxV
  choose D D' hD hD' hdisj using @hD
  exact ⟨{
    disc := d
    isNaturalDisc := hd
    isSmoothLink := fun X => (hd' X).1
    isLinkCurve := fun X => (hd' X).2
    tube := fun c => D c
    isTube := fun c => ⟨(hD c).isEmbedding, (hD c).apply_zero, (hD c).preimage_surface,
      (hD c).mfderiv_one, (hD c).isNormalVector,
      (hD c).image_bottom isSymmetric_sphere, (hD c).image_bottom isSymmetric_radius,
      (hD c).image_top isSymmetric_sphere, (hD c).image_top isSymmetric_radius⟩
    circleTube := fun c => D' c
    isCircleTube := fun c => ⟨(hD' c).isPlaneBundle, (hD' c).apply_zero, (hD' c).preimage_surface,
      (hD' c).mfderiv_one, (hD' c).isNormalVector, hdisj c⟩
    isSmoothSubmanifold := fun c => isSmoothSubmanifold_tubes (hD c) (hD' c) (hdisj c)
    preimage_incl := fun c => preimage_incl_tubes (hD c) (hdisj c)
    isCobordismCurve := fun c => isCobordismCurve_tubes (hD c) (hD' c) (hdisj c) }⟩

end AdditionalLemmas
