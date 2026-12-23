import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Disc

namespace SmillieAffine

open Set Filter Topology

variable {v : Fin 4 → ℂ}

/-- The chart of a developed disc, followed by the member `τ k` of its family, is a chart at the
point `τ k p` of the form asked by `ChartAt`, provided the family is closed under the gluing at
`p`. -/
theorem chartAt_piece {ι : Type} [Finite ι] {τ : ι → (ℂ ≃ᵃ[ℝ] ℂ)} {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : DevelopedDisc v p r τ)
    (h1 : ∀ i, τ i p ∈ segment ℝ (v 0) (v 1) → ∃ j, ∀ x, τ j x = σ₁ v (τ i x))
    (h3 : ∀ i, τ i p ∈ segment ℝ (v 0) (v 3) → ∃ j, ∀ x, τ j x = σ₂ v (τ i x))
    (k : ι) (z : quadrilateralRegion v) (hz : (z : ℂ) = τ k p) :
    ∃ φ ∈ smillieAtlas v, proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) := by
  obtain ⟨φ, hφ, -, hφz⟩ := chartOfDevelopedDisc v p r ι τ hr hD
  have key : ∀ i (y : ℂ) (hy : y ∈ quadrilateralRegion v) (u : ℂ), τ i u = y →
      u ∈ Metric.ball p r → proj v ⟨y, hy⟩ ∈ φ.source ∧ φ (proj v ⟨y, hy⟩) = u := by
    intro i y hy u e hu
    subst e
    exact hφz i u hy hu
  obtain ⟨z, hzR⟩ := z
  change z = τ k p at hz
  subst hz
  have ht : Tendsto (τ k).symm (𝓝 (τ k p)) (𝓝 p) := by
    have := ((τ k).symm.continuous_of_finiteDimensional).tendsto (τ k p)
    rwa [AffineEquiv.symm_apply_apply] at this
  have hev : ∀ᶠ y in 𝓝 (τ k p), (τ k).symm y ∈ Metric.ball p r :=
    ht.eventually (Metric.ball_mem_nhds _ hr)
  refine ⟨compAffine φ (τ k), isSmillieChart_compAffine v hφ (τ k),
    (key k _ hzR p rfl (Metric.mem_ball_self hr)).1, ?_, ?_, ?_⟩
  · filter_upwards [hev] with y hy hyR
    show τ k (φ _) = y
    rw [(key k y hyR _ (AffineEquiv.apply_symm_apply _ _) hy).2, AffineEquiv.apply_symm_apply]
  · intro h
    obtain ⟨j, hj⟩ := h1 k h
    filter_upwards [hev] with u hu huR
    show τ k (φ _) = u
    rw [(key j _ huR _ (by rw [hj, AffineEquiv.apply_symm_apply]) hu).2,
      AffineEquiv.apply_symm_apply]
  · intro h
    obtain ⟨j, hj⟩ := h3 k h
    filter_upwards [hev] with u hu huR
    show τ k (φ _) = u
    rw [(key j _ huR _ (by rw [hj, AffineEquiv.apply_symm_apply]) hu).2,
      AffineEquiv.apply_symm_apply]

/-- (H1) On a simple quadrilateral every point of the region has a Smillie chart that is the
inclusion near it and the inverse of `σ₁` (resp. `σ₂`) on the glued side. -/
theorem chartAt (hv : IsSimpleQuadrilateral v) : ChartAt v := by
  intro z
  by_cases hzE : (z : ℂ) ∈ edgePath v
  swap
  · exact interiorChart v z hzE
  by_cases hzV : (z : ℂ) ∈ range v
  · obtain ⟨r, hr, hD⟩ := developedDisc_vertex hv
    obtain ⟨m, hm⟩ := hzV
    obtain ⟨k, hk⟩ : ∃ k, vertexFamily hv k (v 0) = v m := by
      fin_cases m
      · exact ⟨0, vertexFamily_v0 hv 0⟩
      · exact ⟨1, vertexFamily_v0 hv 1⟩
      · exact ⟨3, vertexFamily_v0 hv 3⟩
      · exact ⟨2, vertexFamily_v0 hv 2⟩
    exact chartAt_piece hr hD (vertexFamily_seg01 hv) (vertexFamily_seg03 hv) k z
      (hm.symm.trans hk.symm)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hzE
  have hopen : ∀ a b : Fin 4, (z : ℂ) ∈ segment ℝ (v a) (v b) →
      (z : ℂ) ∈ openSegment ℝ (v a) (v b) := fun a b h =>
    mem_openSegment_of_ne_left_right (fun e => hzV ⟨a, e⟩) (fun e => hzV ⟨b, e⟩) h
  fin_cases i
  · have hp := hopen 0 1 hi
    obtain ⟨r, hr, hD⟩ := developedDisc_edge₁ hv hp
    exact chartAt_piece hr hD (edgeFamily₁_seg01 hv hp) (edgeFamily₁_seg03 hv hp) 0 z rfl
  · have hz := hopen 1 2 hi
    have e := image_openSegment ℝ (σ₂A hv).toAffineMap (v 0) (v 3)
    have h0 : (σ₂A hv).toAffineMap (v 0) = v 1 := σ₂_v0
    have h3 : (σ₂A hv).toAffineMap (v 3) = v 2 := σ₂_v3' hv
    rw [h0, h3] at e
    rw [← e] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    obtain ⟨r, hr, hD⟩ := developedDisc_edge₂ hv hp
    exact chartAt_piece hr hD (edgeFamily₂_seg01 hv hp) (edgeFamily₂_seg03 hv hp) 1 z hpz.symm
  · have hz := hopen 2 3 hi
    have e := image_openSegment ℝ (σ₁A hv).toAffineMap (v 0) (v 1)
    have h0 : (σ₁A hv).toAffineMap (v 0) = v 3 := σ₁_v0
    have h1 : (σ₁A hv).toAffineMap (v 1) = v 2 := σ₁_v1' hv
    rw [h0, h1] at e
    rw [openSegment_symm ℝ (v 2) (v 3), ← e] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    obtain ⟨r, hr, hD⟩ := developedDisc_edge₁ hv hp
    exact chartAt_piece hr hD (edgeFamily₁_seg01 hv hp) (edgeFamily₁_seg03 hv hp) 1 z hpz.symm
  · have hz := hopen 3 0 hi
    rw [openSegment_symm] at hz
    obtain ⟨r, hr, hD⟩ := developedDisc_edge₂ hv hz
    exact chartAt_piece hr hD (edgeFamily₂_seg01 hv hz) (edgeFamily₂_seg03 hv hz) 0 z rfl

end SmillieAffine
