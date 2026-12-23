/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan
import Canon.Lemmas.Surface.IdealRealization.Incidence
import Canon.Lemmas.Surface.IdealRealization.CuspChartSmooth
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood

/-!
# Discs in a glued space of ideal triangles with boundary

The double of a glued space of finitely many ideal triangles is a surface without boundary in
which the space is closed.  Every open triangle of the mirror image is connected and leaves every
compact set towards its vertices, so a disc of the double whose rim lies in the space lies in the
space.  Hence a simple closed curve of the space which spans a singular disc bounds a disc, and
the open disc does not meet the boundary.

## Main statements

* `Surface.IdealRealization.isClosedEmbedding_toDouble`: the space is closed in its double.
* `Surface.IdealRealization.exists_discMap_of_spans`: the disc of a null-homotopic curve.
-/

open scoped Manifold Topology
open Set Metric Function Canon

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A glued space without boundary sides has plane charts. -/
theorem hasPlaneCharts_of_not_isBoundarySide [Fact (SideLeTwo side)]
    (hb : ∀ f k, ¬ IsBoundarySide side f k) : HasPlaneCharts (IdealRealization side) := by
  intro x
  set e := chartAt (EuclideanHalfSpace 2) x with he
  have hpos : 0 < (e x).1 0 := by
    have h := isInteriorPoint_of_not_isBoundarySide hb x
    rw [ModelWithCorners.isInteriorPoint_iff] at h
    have h' := interior_mono ((extChartAt_target_subset_range (I := 𝓡∂ 2)) x) h
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h'
  let ψ := (Homeomorph.refl (EuclideanSpace ℝ (Fin 2))).toOpenPartialHomeomorphOfImageEq _
    (Skein.SurfaceDiagram.isOpen_setOf_zero_lt_apply_zero) _ rfl
  refine ⟨(e.trans (Skein.SurfaceDiagram.halfPlaneChart ψ fun _ h => h)).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    ⟨⟨mem_chart_source _ x, hpos⟩, mem_univ _⟩⟩

/-- Every open triangle of a glued space has points as near as wished to its vertices. -/
theorem exists_pos_cuspRadius_lt (f : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ cuspRadius side (mk side f x) < ε := by
  set ρ := min ε (1 / 4) / 2 with hρ
  have h0 : 0 < ρ := by
    rw [hρ]
    positivity
  have h1 : ρ < 1 / 4 := by
    rw [hρ]
    linarith [min_le_right ε (1 / 4 : ℝ)]
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨⟨fanPoint ρ 0 (1 / 2), fanPoint_mem_idealTriangle h0 h1 0 ⟨hs.1.le, hs.2.le⟩⟩,
    fanPoint_pos h0 h1 0 hs, ?_⟩
  have hn := norm_cornerCoord_fanPoint h0.le 0 (1 / 2 : ℝ)
  rw [cuspRadius_mk]
  show cuspRadiusFun (fanPoint ρ 0 (1 / 2)) < ε
  rw [cuspRadiusFun_eq (fanPoint_mem_idealTriangle h0 h1 0 ⟨hs.1.le, hs.2.le⟩)
    (hn.trans_lt h1), hn, hρ]
  linarith [min_le_left ε (1 / 4 : ℝ)]

/-- An open triangle is connected. -/
theorem isPreconnected_openFace (f : F) : IsPreconnected (faceNhd side f) := by
  have e : faceNhd side f = mkOfPlane side f '' (idealTriangle ∩ {x | ∀ i, 0 < x i}) := by
    ext z
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, ⟨x.2, hx⟩, mkOfPlane_coe f x⟩
    · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
      exact ⟨⟨x, hx⟩, (mkOfPlane_of_mem f hx).symm, hpos⟩
  rw [e]
  refine IsPreconnected.image ?_ _ ((continuousOn_mkOfPlane side f).mono inter_subset_left)
  refine Convex.isPreconnected (fun x hx y hy a b ha hb hab =>
    ⟨convex_idealTriangle hx.1 hy.1 ha hb hab, fun i => ?_⟩)
  show 0 < a * x i + b * y i
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    simp [hab, hy.2 i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.2 i)) (mul_nonneg hb (hy.2 i).le)

/-- Every point of a triangle is a limit of points of the open triangle. -/
theorem mk_mem_closure_faceNhd (f : F) (x : idealTriangle) :
    mk side f x ∈ closure (faceNhd side f) := by
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  have hopen := (isOpen_iff.1 hV f)
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hopen
  set p : ℝ → Fin 3 → ℝ := fun t => (1 - t) • (x : Fin 3 → ℝ) + t • (centre : Fin 3 → ℝ) with hp
  have hp0 : p 0 = (x : Fin 3 → ℝ) := by simp [hp]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ W :=
    (show Continuous p by fun_prop).continuousAt.eventually (hW.mem_nhds (by
      rw [hp0]
      exact (Set.ext_iff.1 hWV x).2 hxV))
  have hlo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  have hhi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, htW, ht0, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (hlo.and hhi)).exists
  have ht0' : (0 : ℝ) < t := ht0
  have ht1' : t < 1 := ht1
  have hmem : p t ∈ idealTriangle :=
    convex_idealTriangle x.2 centre.2 (by linarith) ht0'.le (by ring)
  refine ⟨mk side f ⟨p t, hmem⟩, (Set.ext_iff.1 hWV ⟨p t, hmem⟩).1 htW, ⟨p t, hmem⟩, rfl,
    fun i => ?_⟩
  show 0 < (1 - t) * (x : Fin 3 → ℝ) i + t * (1 / 3)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (idealTriangle_nonneg x.2 i))
    (by positivity)

/-- An open set which contains an open triangle lies in no compact set. -/
theorem not_faceNhd_subset_of_isCompact {K : Set (IdealRealization side)} (hK : IsCompact K)
    (f : F) : ¬ faceNhd side f ⊆ K := by
  intro h
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨_, h ⟨centre, rfl, fun _ => by norm_num [centre]⟩⟩
    continuous_cuspRadius.continuousOn
  obtain ⟨x, hx, hlt⟩ := exists_pos_cuspRadius_lt (side := side) f (cuspRadius_pos z)
  exact absurd (hmin (h ⟨x, rfl, hx⟩)) (not_le.2 hlt)

variable [hs : Fact (SideLeTwo side)]

/-- The glued space is closed in its double. -/
theorem isClosedEmbedding_toDouble : Topology.IsClosedEmbedding (toDouble side) := by
  refine .of_continuous_injective_isClosedMap (continuous_map _ Sum.inl_injective _ _)
    (injective_toDouble hs.out) fun C hC => ?_
  have e : toDouble side '' C = ⋃ f : F, (fun p : (_ : F ⊕ F) × idealTriangle =>
      mk (doubleSide side) p.1 p.2) '' (Sigma.mk (Sum.inl f) '' (mk side f ⁻¹' C)) := by
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨f, x, rfl⟩ := exists_rep w
      exact ⟨f, ⟨Sum.inl f, x⟩, ⟨x, hw, rfl⟩, rfl⟩
    · rintro ⟨f, -, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [e]
  refine LocallyFinite.isClosed_iUnion ?_ fun f => isClosedMap_sigma_mk
    (sideLeTwo_doubleSide hs.out) _ (isClosedMap_sigmaMk _ (hC.preimage (continuous_mk side f)))
  refine ((locallyFinite_range_mk (sideLeTwo_doubleSide hs.out)).comp_injective
    Sum.inl_injective).subset fun f => ?_
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact mem_range_self x

/-- An open triangle of the mirror image does not meet the space. -/
theorem disjoint_faceNhd_inr (f : F) :
    Disjoint (faceNhd (doubleSide side) (Sum.inr f)) (range (toDouble side)) := by
  rw [disjoint_right]
  rintro _ ⟨w, rfl⟩ hmem
  obtain ⟨g, x, rfl⟩ := exists_rep w
  exact Sum.inl_ne_inr (eq_of_mk_mem_faceNhd (sideLeTwo_doubleSide hs.out) hmem)

/-- A boundary point of the space is no interior point of it in the double. -/
theorem toDouble_notMem_interior_range {z : IdealRealization side}
    (hz : z ∈ (𝓡∂ 2).boundary (IdealRealization side)) :
    toDouble side z ∉ interior (range (toDouble side)) := by
  rw [boundary_eq] at hz
  obtain ⟨f, x, j, rfl, hj, hb⟩ := hz
  intro hint
  have hb' : IsBoundarySide side f (- -j) := by rwa [neg_neg]
  have hne : (Sum.inl f, j) ≠ ((Sum.inr f : F ⊕ F), -j) := fun e =>
    Sum.inl_ne_inr (Prod.mk.inj e).1
  have hside : doubleSide side (Sum.inl f) j = doubleSide side (Sum.inr f) (-j) := by
    rw [doubleSide_inr_of_boundary hb', neg_neg, doubleSide_inl]
  have hmir : toDouble side (mk side f x) =
      mk (doubleSide side) (Sum.inr f) (IdealTriangulation.sideSwap (-j) j x) := by
    rw [toDouble_mk]
    exact mk_eq_mk_of_glued (sideGlued_sideSwap hne hside hj)
  rw [hmir] at hint
  obtain ⟨w, hw, hw'⟩ := _root_.mem_closure_iff.1 (mk_mem_closure_faceNhd (side := doubleSide side)
    (Sum.inr f) (IdealTriangulation.sideSwap (-j) j x)) _ isOpen_interior hint
  exact disjoint_left.1 (disjoint_faceNhd_inr f) hw' (interior_subset hw)

/-- **The disc of a curve.**  A simple closed curve of the glued space which spans a singular
disc bounds a disc of the space whose inside is open and misses the boundary. -/
theorem exists_discMap_of_spans {Φ : ℂ → IdealRealization side}
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hi : InjOn Φ (sphere 0 1)) :
    ∃ G : ℂ → IdealRealization side, IsDiscMap G ∧ G '' sphere 0 1 = Φ '' sphere 0 1 ∧
      IsOpen (G '' ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, G z ∉ (𝓡∂ 2).boundary (IdealRealization side) := by
  set j := toDouble side
  have hj : Topology.IsClosedEmbedding j := isClosedEmbedding_toDouble
  have hX : HasPlaneCharts (IdealRealization (doubleSide side)) :=
    hasPlaneCharts_of_not_isBoundarySide (not_isBoundarySide_doubleSide hs.out)
  have : T2Space (IdealRealization (doubleSide side)) :=
    t2Space_of_sideLeTwo (sideLeTwo_doubleSide hs.out)
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_injOn_sphere hX (F := j ∘ Φ)
    (hj.continuous.comp_continuousOn hΦ) (fun a ha b hb e => hi ha hb (hj.injective e))
  set U := D '' ball 0 1
  have hUo : IsOpen U := hD.isOpen_image_ball hX
  have hrim : D '' sphere 0 1 ⊆ range j := by
    rw [hDs, image_comp]
    exact image_subset_range _ _
  have hsplit : D '' closedBall 0 1 = U ∪ D '' sphere 0 1 := by
    rw [← image_union, ball_union_sphere]
  -- the open disc lies in the space
  have hU : U ⊆ range j := by
    intro u hu
    by_contra hur
    obtain ⟨g, y, rfl⟩ := exists_rep u
    rcases g with f | f
    · exact hur ⟨mk side f y, rfl⟩
    obtain ⟨w, hwU, hwT⟩ := _root_.mem_closure_iff.1
        (mk_mem_closure_faceNhd (side := doubleSide side)
      (Sum.inr f) y) U hUo hu
    have hsub : faceNhd (doubleSide side) (Sum.inr f) ⊆ U ∪ (D '' closedBall 0 1)ᶜ := by
      intro v hv
      by_cases h : v ∈ D '' closedBall 0 1
      · rw [hsplit] at h
        rcases h with h | h
        · exact Or.inl h
        · exact absurd (hrim h) (disjoint_left.1 (disjoint_faceNhd_inr f) hv)
      · exact Or.inr h
    have hT := (isPreconnected_openFace (side := doubleSide side) (Sum.inr f))
      |>.subset_left_of_subset_union hUo hD.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hsub ⟨w, hwT, hwU⟩
    exact not_faceNhd_subset_of_isCompact hD.isCompact_image _
      (hT.trans (image_mono ball_subset_closedBall))
  have hall : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ range j := fun z hz => by
    have := mem_image_of_mem D hz
    rw [hsplit] at this
    exact this.elim (fun h => hU h) fun h => hrim h
  have : Nonempty (IdealRealization side) := ⟨Φ 0⟩
  set G : ℂ → IdealRealization side := invFun j ∘ D
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1, j (G z) = D z := fun z hz => invFun_eq (hall z hz)
  refine ⟨G, ⟨hj.isInducing.continuousOn_iff.2 (hD.continuousOn.congr hG),
    fun a ha b hb e => hD.injOn ha hb (by rw [← hG a ha, ← hG b hb, e])⟩, ?_, ?_,
        fun z hz hzb => ?_⟩
  · apply hj.injective.image_injective
    rw [← image_comp, ← image_comp, ← hDs]
    exact image_congr fun z hz => hG z (sphere_subset_closedBall hz)
  · have e : G '' ball 0 1 = j ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hG z (ball_subset_closedBall hz)).symm⟩
      · rintro ⟨z, hz, e⟩
        exact ⟨z, hz, hj.injective ((hG z (ball_subset_closedBall hz)).trans e)⟩
    rw [e]
    exact hUo.preimage hj.continuous
  · have hmem : j (G z) ∈ interior (range j) :=
      interior_maximal hU hUo ⟨z, hz, (hG z (ball_subset_closedBall hz)).symm⟩
    exact toDouble_notMem_interior_range hzb hmem

end Surface.IdealRealization
