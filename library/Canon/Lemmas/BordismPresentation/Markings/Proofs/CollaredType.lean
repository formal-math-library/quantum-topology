/-
The type of a compact part of a surface bordered by collared circles.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Bordism.ConnectedType
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Compatible
import Canon.Bridge.Proofs.Surface.SymmetricBand
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Surface.PlanarSubset.Basic
import Canon.Manifold3.Fibration.Proofs.BoundaryPieces
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Compact parts bordered by collared circles

A compact connected part of an orientable surface without boundary which, in finitely many
disjoint open annuli, is one half, and near each of its other points is everything, is a surface of
some type `(g, n, 0)`: a neighbourhood of it can be made smooth so that the annuli stay round
annuli of the plane near their middle circles, and compact smooth oriented surfaces have types.
Its boundary is the middle circles of the annuli.

## Main results

* `BordismPresentation.Markings.exists_isOfType_of_collars`
-/

noncomputable section

open Set Topology Surface TopologicalSpace
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

/-- The Euclidean plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The complex numbers as the Euclidean plane. -/
private def plane : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- Polar coordinates are an open embedding of the annulus in the plane. -/
private theorem isOpenEmbedding_polar :
    IsOpenEmbedding fun q : Circle × ℝ => Real.exp q.2 • (q.1 : ℂ) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((Homeomorph.prodCongr (.refl _ : Circle ≃ₜ Metric.sphere (0 : ℂ) 1)
      Real.expOrderIso.toHomeomorph).trans (homeomorphUnitSphereProd ℂ).symm).isOpenEmbedding

/-- The complement of the open unit disc is flattened by charts near its edge. -/
private theorem exists_subdomainChart_compl_disc {v : E2} (hv : ‖v‖ = 1) :
    ∃ c : Manifold.SubdomainChart 2 {w : E2 | 1 ≤ ‖w‖}, v ∈ c.toFlat.source := by
  have hsq : ContDiff ℝ ∞ fun w : E2 => ‖w‖ ^ 2 - 1 := (contDiff_norm_sq ℝ).sub contDiff_const
  obtain ⟨c, hc, -⟩ := Manifold.exists_subdomainChart_superlevel (m := 1) (p := v)
    (K := {w : E2 | 1 ≤ ‖w‖}) hsq.contMDiff
    (fun w => by simp) (fun w hw (t : ℝ) => ⟨(t / 2) • w, by
      have h1 : ‖w‖ ^ 2 = 1 := sub_eq_zero.1 hw
      rw [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_norm_sq_apply]
      show (2 : ℕ) • inner ℝ w ((t / 2) • w) = t
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h1, nsmul_eq_mul]
      push_cast
      ring⟩) (by simp [hv])
  exact ⟨c, hc⟩

/-- An open set covered by a smooth family of charts is a smooth surface with these charts. -/
private theorem exists_isManifold_of_isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    {A : Set (OpenPartialHomeomorph Y ℂ)} (hA : Canon.IsSmoothFamily A) {W : Opens Y}
    (hne : Nonempty W) (hW : ∀ y : W, ∃ χ ∈ A, (y : Y) ∈ χ.source) :
    ∃ _ : ChartedSpace E2 W, IsManifold (𝓡 2) ∞ W ∧
      ∀ χ ∈ A, (χ.subtypeRestr hne).transHomeomorph plane.toHomeomorph ∈ atlas E2 W := by
  let c (χ : OpenPartialHomeomorph Y ℂ) : OpenPartialHomeomorph W E2 :=
    (χ.subtypeRestr hne).transHomeomorph plane.toHomeomorph
  choose χ hχ hy using hW
  let _ : ChartedSpace E2 W :=
    ⟨c '' A, fun y => c (χ y), fun y => by simpa [c] using hy y, fun y => mem_image_of_mem c (hχ y)⟩
  refine ⟨_, isManifold_of_contDiffOn _ _ _ ?_, fun χ => mem_image_of_mem c⟩
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hsymm : ∀ z ∈ (c a).target, ((c a).symm z : Y) = a.symm (plane.symm z) := fun z hz =>
    a.subtypeRestr_symm_apply hne hz
  refine ContDiffOn.congr (f := plane ∘ (b ∘ a.symm) ∘ plane.symm) (fun z hz => ?_)
    fun z hz => congrArg (plane ∘ b) (hsymm z hz.1.1)
  have hza : plane.symm z ∈ a.target := a.subtypeRestr_target_subset hne hz.1.1
  have h := hA b hb (a.symm (plane.symm z)) (by
    rw [← hsymm z hz.1.1]
    simpa [c] using hz.1.2) a ha (a.map_target hza)
  rw [a.right_inv hza] at h
  exact (plane.contDiff.contDiffAt.comp z
    (h.contDiffAt.comp z plane.symm.contDiff.contDiffAt)).contDiffWithinAt

/-- A compact connected part of an orientable surface bordered by collared circles has a type,
and its non-planar points are those of the circles. -/
theorem exists_isOfType_of_collars {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] (hY : Canon.HasPlaneCharts Y)
    (hYo : Canon.IsOrientableManifold 2 Y) {ι : Type} [Finite ι] {κ : ι → Circle × ℝ → Y}
    (hκ : ∀ i, IsOpenEmbedding (κ i))
    (hκd : Pairwise fun i j => Disjoint (range (κ i)) (range (κ j))) {Q : Set Y} (hQ : IsCompact Q)
    (hQc : IsConnected Q) (hmem : ∀ i p, κ i p ∈ Q ↔ 0 ≤ p.2)
    (hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ i z, κ i (z, 0) = y) :
    ∃ g n, IsOfType ↥Q g n 0 ∧ ∀ y : Q, ¬ IsPlanarAt y ↔ ∃ i z, κ i (z, 0) = y := by
  have : LocallyCompactSpace Y := by
    choose c hc using hY
    let _ : ChartedSpace ℂ Y := ⟨range c, c, hc, mem_range_self⟩
    exact ChartedSpace.locallyCompactSpace ℂ Y
  -- the annuli as charts
  let χ (i : ι) : OpenPartialHomeomorph Y ℂ := ((hκ i).toOpenPartialHomeomorph (κ i)).symm.trans
    (isOpenEmbedding_polar.toOpenPartialHomeomorph _)
  have hχs : ∀ i, (χ i).source = range (κ i) := fun i => by simp [χ]
  have hχ : ∀ i p, χ i (κ i p) = Real.exp p.2 • (p.1 : ℂ) := fun i p => by
    simp [χ, (hκ i).toOpenPartialHomeomorph_left_inv]
  have hχA : Canon.IsSmoothFamily (range χ) := by
    refine Canon.isSmoothFamily_of_agreesAffinely ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ y hi hj
    rw [hχs] at hi hj
    obtain rfl : i = j := by_contra fun h => disjoint_left.1 (hκd h) hi hj
    exact .refl _ _
  -- a smooth surface round the part
  have hK : IsCompact (⋃ i, range fun z => κ i (z, 0)) := isCompact_iUnion fun i =>
    isCompact_range ((hκ i).continuous.comp (by fun_prop))
  obtain ⟨A, hA, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hY hχA hK (fun y hy => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
    exact ⟨χ i, mem_range_self i, hχs i ▸ mem_range_self _⟩) hQ
  let W : Opens Y := ⟨⋃ a ∈ A, a.source, isOpen_biUnion fun a _ => a.open_source⟩
  have hQW : Q ⊆ W := fun y hy => by
    obtain ⟨a, ha, hya⟩ := hcov y (.inr hy)
    exact mem_biUnion ha hya
  have hne : Nonempty W := (hQc.nonempty.mono hQW).to_subtype
  obtain ⟨_, _, hatlas⟩ := exists_isManifold_of_isSmoothFamily hA hne fun y =>
    (mem_iUnion₂.1 y.2).imp fun _ ⟨h, h'⟩ => ⟨h, h'⟩
  let K : Set W := Subtype.val ⁻¹' Q
  have hflat : ∀ y : K, ∃ c : Manifold.SubdomainChart 2 K, (y : W) ∈ c.toFlat.source := by
    rintro ⟨y, hy⟩
    obtain hi | ⟨i, z, hz⟩ := hor y hy
    · exact Manifold.SubdomainChart.exists_of_mem_interior
        (preimage_interior_subset_interior_preimage continuous_subtype_val hi)
    obtain ⟨a, ha, hya, has, hak⟩ := hkeep y (mem_iUnion.2 ⟨i, z, hz⟩) (χ i) (mem_range_self i)
      (by rw [hχs, ← hz]; exact mem_range_self _)
    let e := (a.subtypeRestr hne).transHomeomorph plane.toHomeomorph
    have hes : ∀ w ∈ e.source, ∃ p, κ i p = w ∧ ‖e w‖ = Real.exp p.2 := fun w hw => by
      have hwa : (w : Y) ∈ a.source := by simpa [e] using hw
      obtain ⟨p, hp⟩ := (hχs i).le (has hwa)
      refine ⟨p, hp, ?_⟩
      show ‖plane (a w)‖ = _
      rw [plane.norm_map, hak hwa, ← hp, hχ, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hye : y ∈ e.source := by simpa [e] using hya
    obtain ⟨c, hc⟩ := exists_subdomainChart_compl_disc (v := e y) (by
      obtain ⟨p, hp, h⟩ := hes y hye
      rw [h, (hκ i).injective (hp.trans hz.symm), Real.exp_zero])
    have he := IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) (hatlas a ha)
    refine ⟨⟨e.trans c.toFlat, ?_, ?_, fun w hw => ?_⟩, hye, hc⟩
    · exact c.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
        fun w hw => hw.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
        (c.contMDiffOn_symm.mono inter_subset_left) fun w hw => hw.2
    · obtain ⟨p, hp, h⟩ := hes w hw.1
      refine .trans ?_ (c.mem_iff _ hw.2)
      show (w : Y) ∈ Q ↔ 1 ≤ ‖e w‖
      rw [← hp, hmem, h, Real.one_le_exp_iff]
  let _ := Manifold.SubdomainChart.chartedSpace hflat
  have := Manifold.SubdomainChart.isManifold hflat
  obtain ⟨oW⟩ :=
    (hYo.of_isOpenEmbedding W.isOpen.isOpenEmbedding_subtypeVal).isSmoothlyOrientable
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_bijective_mfderiv (f := (Subtype.val : K → W))
    ⟨.ofOther oW⟩ ((Manifold.SubdomainChart.contMDiff_val hflat).of_le (by simp))
    (Manifold.SubdomainChart.bijective_mfderiv_val hflat)
  -- its type
  let h : K ≃ₜ Q :=
    { toFun := fun y => ⟨y, y.2⟩
      invFun := fun y => ⟨⟨y, hQW y.2⟩, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have := h.symm.compactSpace
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQc
  obtain ⟨L, B, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  obtain ⟨g, n, hgn⟩ := BordismB.exists_isOfType_of_connectedSpace B (e.toHomeomorph.trans h)
  refine ⟨g, n, hgn, fun y => ?_⟩
  have hpl : ∀ x : Y, IsPlanarAt x := fun x => by
    obtain ⟨φ, hφ⟩ := hY x
    exact ⟨φ.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using hφ⟩
  have hfr := image_not_isPlanarAt_eq_frontier hQ.isClosed fun x _ => hpl x
  rw [hQ.isClosed.frontier_eq] at hfr
  have hy : ¬ IsPlanarAt y ↔ (y : Y) ∉ interior Q := by
    have := Set.ext_iff.1 hfr y
    simp only [mem_image, mem_sdiff, y.2, true_and] at this
    exact ⟨fun h => this.1 ⟨y, h, rfl⟩, fun h => by
      obtain ⟨z, hz, e⟩ := this.2 h
      exact Subtype.val_injective e ▸ hz⟩
  rw [hy]
  refine ⟨(hor y y.2).resolve_left, ?_⟩
  rintro ⟨i, z, hz⟩ hint
  -- the collar leaves the part on one side
  have hc : ContinuousAt (fun t : ℝ => κ i (z, t)) 0 :=
    ((hκ i).continuous.comp (by fun_prop)).continuousAt
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (isOpen_interior.mem_nhds (hz ▸ hint)))
  have h := interior_subset (hsub (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith))
  have := (hmem i (z, -(ε / 2))).1 h
  simp only at this
  linarith

end BordismPresentation.Markings
