/-
A surface off the tube that compresses in the filling gives a smaller one with meridian discs.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.CappedSteps
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.MeridianPosition
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Squeeze

/-!
# The step through the filling

A labelled surface that misses the tube and is not π₁-injective in the filling is compressed along
a disc that may cross the core. Squeezed so that its rim stays outside the tube and then moved to
meridian position, the compressed surface is a capped surface of smaller weight. It is labelled,
as the meridians fix the stars of the vertices fixed by the torus.

## Main results

* `Manifold3.CyclicSurgery.IsTubeExterior.exists_squeezed_chart`
* `Manifold3.CyclicSurgery.IsTubeExterior.exists_capped_lt`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {W M : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {j : C(M, W)} {ν : Circle × ℂ → W}

omit [CompactSpace W] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A compression chart is squeezed to one with the same compressed surface and with its outer
shell in a compact set off the closed tube, if the surface misses the closed tube. -/
theorem IsTubeExterior.exists_squeezed_chart (h : IsTubeExterior j ν) {A : Set W}
    (hoff : Disjoint A (ν '' (univ ×ˢ closedBall 0 1)))
    {e : letI := spaceHalfCharts W; OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) W}
    (he : letI := spaceHalfCharts W; IsCompressionChart A e) :
    letI := spaceHalfCharts W
    ∃ (e₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) W) (ρ : ℝ) (X : Set W),
      IsCompressionChart A e₁ ∧ compressed A e₁ = compressed A e ∧ 0 < ρ ∧ ρ < 1 ∧
      IsCompact X ∧ Disjoint X (ν '' (univ ×ˢ closedBall 0 1)) ∧
      ∀ p ∈ e₁.source, ρ < ‖p.1‖ → e₁ p ∈ X := by
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  set Tb := ν '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hTb : IsClosed Tb :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  set O := e.source ∩ e ⁻¹' Tbᶜ
  have hO : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source hTb.isOpen_compl
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (isCompact_Icc (a := (-(7 / 8) : ℝ)) (b := 7 / 8))).exists_cthickening_subset_open hO
      (fun p hp => by
        have h1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
        have hs := he.mem_source (p := p) (by linarith)
          ((abs_le.2 hp.2).trans_lt (by norm_num))
        exact ⟨hs, disjoint_left.1 hoff ((he.mem_iff p hs).2 h1)⟩)
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ one_half_pos
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  set band : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {p | |‖p.1‖ - 1| ≤ δ ∧ |p.2| ≤ 7 / 8}
  have hband : band ⊆ O := fun p ⟨hp, hpt⟩ => by
    have hr : 0 < ‖p.1‖ := by linarith [(abs_le.1 hp).1]
    refine hthick (mem_cthickening_of_dist_le p (‖p.1‖⁻¹ • p.1, p.2) δ₀ _
      ⟨by simp [norm_smul, hr.ne'], abs_le.1 hpt⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
      show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    calc |1 - ‖p.1‖⁻¹| * ‖p.1‖ = |‖p.1‖ - 1| := by
          rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, sub_mul, one_mul,
            inv_mul_cancel₀ hr.ne']
      _ ≤ δ₀ := hp.trans (min_le_left _ _)
  have hbandc : IsCompact band := by
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (IsClosed.inter
        (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |‖p.1‖ - 1|) (by fun_prop)
          continuous_const)
        (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) (by fun_prop)
          continuous_const)) fun p ⟨hp, hpt⟩ => ⟨?_, ?_⟩
    · exact mem_closedBall_zero_iff.2 (by linarith [(abs_le.1 hp).2])
    · exact abs_le.1 (hpt.trans (by norm_num))
  -- outside the disc everything is squeezed into the band
  set Hx : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := squeeze one_pos hδ
  set Ht : ℝ ≃ₜ ℝ := squeeze (show (0 : ℝ) < 3 / 4 by norm_num) one_half_pos
  set B := ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ Ioo (-1 : ℝ) 1
  have hxle : ∀ x, ‖x‖ ≤ 1 → Hx x = x := fun x hx => squeeze_of_norm_le one_pos hδ hx
  have hxgt : ∀ x, 1 < ‖x‖ → ‖Hx x‖ = 1 + δ * (‖x‖ - 1) := fun x hx =>
    norm_squeeze_of_lt one_pos hδ hx
  have htle : ∀ t, |t| ≤ 3 / 4 → Ht t = t := fun t ht => squeeze_of_norm_le _ _ ht
  have htgt : ∀ t, 3 / 4 < |t| → |Ht t| = 3 / 4 + 1 / 2 * (|t| - 3 / 4) := fun t ht =>
    norm_squeeze_of_lt (E := ℝ) _ _ ht
  have hmap : ∀ p ∈ B, ‖Hx p.1‖ < 2 ∧ |Ht p.2| ≤ 7 / 8 ∧
      (1 - δ < ‖p.1‖ → |‖Hx p.1‖ - 1| ≤ δ) := by
    intro p hp
    have h1 := mem_ball_zero_iff.1 hp.1
    have h2 := abs_lt.2 hp.2
    refine ⟨?_, ?_, fun h3 => ?_⟩
    · rcases le_or_gt ‖p.1‖ 1 with hle | hgt
      · rw [hxle _ hle]; linarith
      · rw [hxgt _ hgt]; nlinarith
    · rcases le_or_gt |p.2| (3 / 4) with hle | hgt
      · rw [htle _ hle]; linarith
      · rw [htgt _ hgt]; linarith
    · rcases le_or_gt ‖p.1‖ 1 with hle | hgt
      · rw [hxle _ hle, abs_le]; constructor <;> linarith
      · rw [hxgt _ hgt, add_sub_cancel_left, abs_of_pos (mul_pos hδ (sub_pos.2 hgt))]
        nlinarith
  set e₁ := ((Hx.prodCongr Ht).toOpenPartialHomeomorph.trans e).restrOpen B
    (isOpen_ball.prod isOpen_Ioo)
  have he₁ : ∀ p, e₁ p = e (Hx p.1, Ht p.2) := fun p => rfl
  have hHs : ∀ p ∈ B, (Hx p.1, Ht p.2) ∈ e.source := fun p hp =>
    he.mem_source (hmap p hp).1 ((hmap p hp).2.1.trans_lt (by norm_num))
  have hsrc : e₁.source = B := by
    refine Subset.antisymm inter_subset_right fun p hp => ⟨?_, hp⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hHs p hp⟩
  have hrad : ∀ p ∈ B, ‖Hx p.1‖ = 1 ↔ ‖p.1‖ = 1 := fun p _ => by
    rcases le_or_gt ‖p.1‖ 1 with hle | hgt
    · rw [hxle _ hle]
    · rw [hxgt _ hgt]
      exact iff_of_false (by nlinarith [mul_pos hδ (sub_pos.2 hgt)]) hgt.ne'
  have he₁c : IsCompressionChart A e₁ :=
    ⟨hsrc, by simp [boundary_halfSpaceChartedSpace (𝓡 3), ← (𝓡∂ 3).compl_boundary],
      fun p hp => by
        rw [hsrc] at hp
        rw [he₁, he.mem_iff _ (hHs p hp), hrad p hp]⟩
  refine ⟨e₁, 1 - δ, e '' band, he₁c, ?_, by linarith, by linarith,
    hbandc.image_of_continuousOn (e.continuousOn.mono fun p hp => (hband hp).1), ?_,
    fun p hp hρ => ?_⟩
  · ext x
    by_cases hx : x ∈ e₁.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e₁.source, e₁ p = x :=
        ⟨e₁.symm x, e₁.map_target hx, e₁.right_inv hx⟩
      rw [IsCompressionChart.mem_compressed_iff hp, he₁,
        IsCompressionChart.mem_compressed_iff (hHs p (hsrc ▸ hp))]
      have hprof : compressionProfile (Ht p.2) = compressionProfile p.2 := by
        rcases le_or_gt |p.2| (3 / 4) with hle | hgt
        · rw [htle _ hle]
        · rw [compressionProfile.eq_one hgt.le, compressionProfile.eq_one]
          rw [htgt _ hgt]
          linarith
      rw [hprof]
      rcases le_or_gt ‖p.1‖ 1 with hle | hgt
      · rw [hxle _ hle]
      · rw [hxgt _ hgt]
        have := compressionProfile.le_one p.2
        refine iff_of_false (fun h2 => ?_) fun h2 => ?_
        · nlinarith
        · nlinarith [mul_pos hδ (sub_pos.2 hgt)]
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem hx,
        he.mem_compressed_iff_of_notMem_core]
      rintro ⟨p, hp, rfl⟩
      have hpB : p ∈ B := ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt
        one_lt_two), abs_lt.1 ((abs_le.2 hp.2).trans_lt (by norm_num))⟩
      refine hx ?_
      have := e₁.map_source (hsrc.symm ▸ hpB : p ∈ e₁.source)
      rwa [he₁, hxle _ (mem_closedBall_zero_iff.1 hp.1), htle _ (abs_le.2 hp.2)] at this
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact (hband hp).2
  · rw [hsrc] at hp
    exact mem_image_of_mem e (x := (Hx p.1, Ht p.2)) ⟨(hmap p hp).2.2 hρ, (hmap p hp).2.1⟩

omit [T2Space W] [CompactSpace W] in
/-- The image of a smooth two-sided surface under a diffeomorphism is one. -/
theorem isSmoothTwoSidedSurface_image_diffeomorph {A : Set W}
    (hA : letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
      IsSmoothTwoSidedSurface A) (Ψ : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) :
    letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
    IsSmoothTwoSidedSurface (Ψ '' A) := by
  obtain ⟨hAc, U, f, hU, hf, hAU, hreg⟩ := isSmoothTwoSidedSurface_spaceHalfCharts_iff.1 hA
  refine isSmoothTwoSidedSurface_spaceHalfCharts_iff.2 ⟨Ψ.toHomeomorph.isClosed_image.2 hAc,
    Ψ.symm ⁻¹' U, f ∘ Ψ.symm, hU.preimage Ψ.symm.continuous,
    hf.comp Ψ.symm.contMDiff.contMDiffOn fun _ hy => hy, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hAU] at hx
      simpa using hx
    · intro hy
      exact ⟨Ψ.symm y, by rw [hAU]; exact hy, Ψ.apply_symm_apply y⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := hreg x hx
    have hxU : x ∈ U := (hAU ▸ hx : x ∈ {y ∈ U | f y = 0}).1
    have hΨd : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ x :=
      (Ψ.contMDiff x).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ Ψ.symm) (Ψ x) := by
      refine MDifferentiableAt.comp (Ψ x) ?_
        ((Ψ.symm.contMDiff (Ψ x)).mdifferentiableAt (by simp))
      rw [Ψ.symm_apply_apply]
      exact (hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
    refine ⟨mfderiv (𝓡 3) (𝓡 3) Ψ x v, fun h0 => hv ?_⟩
    have hc := mfderiv_comp x hfd hΨd
    rw [show (f ∘ Ψ.symm) ∘ Ψ = f from funext fun y => congrArg f (Ψ.symm_apply_apply y)] at hc
    rw [hc]
    exact h0

namespace IsTubeExterior

variable {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A labelled surface that misses the tube and is not π₁-injective in the filling gives a
labelled capped surface of smaller weight, when meridians fix the stars of the vertices fixed by
the torus. -/
theorem exists_capped_lt (h : IsTubeExterior j ν) {A : Set W} (hA : IsCappedSurface ν A ∅)
    (hinj : ¬ Canon.IsPi1Injective A)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hmer : ∀ (b : M) (z : Circle) (m : Path b b),
      (∀ t, j (m t) ∈ ν '' ({z} ×ˢ sphere 0 1)) →
      ∀ (p : Path.Homotopic.Quotient x₀ b) (v : V),
      (∀ l : Path b b, (∀ t, j (l t) ∈ ν '' (univ ×ˢ sphere 0 1)) →
        FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v) →
      ∀ w, w = v ∨ T.Adj v w →
        FundamentalGroup.fromPath ((p.trans (.mk m)).trans p.symm) • w = w)
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (j ⁻¹' A)ᶜ)
    (hside : SidesNear T L) :
    ∃ (A' : Set W) (Z' : Set Circle), IsCappedSurface ν A' Z' ∧
      (∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (j ⁻¹' A')ᶜ,
        SidesNear T L') ∧
      surfaceWeight A' < surfaceWeight A := by
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have hint : (𝓡∂ 3).interior W = univ := by
    simp [boundary_halfSpaceChartedSpace (𝓡 3), ← (𝓡∂ 3).compl_boundary]
  obtain ⟨e, F, he, hF, hB, hno, -⟩ :=
    exists_compressionData_of_not_isPi1Injective hA.smooth hinj
  have hlt := he.surfaceWeight_compressed_lt hA.smooth hB hno hB.nonempty_homeomorph_sphere
  obtain ⟨ρA, hρA, hcapA⟩ := hA.exists_capped
  set Tb := ν '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hoff : Disjoint A Tb := disjoint_left.2 fun _ hx ⟨⟨z, w⟩, ⟨_, hw⟩, hq⟩ =>
    notMem_empty z ((hcapA z w ((mem_closedBall_zero_iff.1 hw).trans_lt hρA)).1 (hq ▸ hx))
  obtain ⟨e₁, ρ, X, he₁, heq, hρ0, hρ1, hXc, hXT, houter₁⟩ := h.exists_squeezed_chart hoff he
  rw [← heq] at hB hlt
  -- the diffeomorphism to meridian position fixes the surface and the shell
  obtain ⟨R₁, hR₁, hX₀⟩ : ∃ R₁, 1 < R₁ ∧ IsCapped ν (A ∪ X) ∅ R₁ :=
    exists_isCapped_congr (A := ∅) h.isOpenEmbedding one_lt_two
      (fun z w _ => iff_of_false (notMem_empty _) (notMem_empty _))
      (hA.smooth.1.isCompact.union hXc) (disjoint_union_left.2 ⟨hoff, hXT⟩)
      fun x hx => iff_of_false hx (notMem_empty x)
  obtain ⟨Ψ, Z, ρ', hΨ, hZ, hρ', hcap⟩ :=
    exists_diffeomorph_isCapped h.isOpenEmbedding h.isLocalDiffeomorph hB
      (R := (1 + R₁) / 2) (by linarith)
  have hfix : ∀ x ∈ A ∪ X, Ψ x = x := fun x hx => hΨ x fun ⟨⟨z, w⟩, ⟨_, hw⟩, hq⟩ =>
    notMem_empty z ((hX₀ z w (by
      have := mem_closedBall_zero_iff.1 hw
      linarith)).1 (hq ▸ hx))
  have hΨA : ∀ x, Ψ x ∈ A ↔ x ∈ A := fun x =>
    ⟨fun hx => Ψ.injective (hfix _ (Or.inl hx)) ▸ hx, fun hx => (hfix x (Or.inl hx)).symm ▸ hx⟩
  set e₂ := e₁.transHomeomorph Ψ.toHomeomorph
  have he₂e : ∀ p, e₂ p = Ψ (e₁ p) := fun p => rfl
  have hsrc₂ : e₂.source = e₁.source := rfl
  have he₂ : IsCompressionChart A e₂ :=
    ⟨he₁.source_eq, hint ▸ subset_univ _, fun p hp => (hΨA _).trans (he₁.mem_iff p hp)⟩
  have htgt₂ : ∀ x, Ψ x ∈ e₂.target ↔ x ∈ e₁.target := fun x => by
    show Ψ.symm (Ψ x) ∈ e₁.target ↔ _
    rw [Ψ.symm_apply_apply]
  have hcomp : compressed A e₂ = Ψ '' compressed A e₁ := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, Ψ x = y := ⟨Ψ.symm y, Ψ.apply_symm_apply y⟩
    have hΨi : Injective (Ψ : W → W) := Ψ.injective
    rw [hΨi.mem_set_image]
    by_cases hx : x ∈ e₁.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e₁.source, e₁ p = x :=
        ⟨e₁.symm x, e₁.map_target hx, e₁.right_inv hx⟩
      rw [← he₂e, IsCompressionChart.mem_compressed_iff (hsrc₂ ▸ hp),
        IsCompressionChart.mem_compressed_iff hp]
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem (mt (htgt₂ x).1 hx),
        IsCompressionChart.mem_compressed_iff_of_notMem hx, hΨA]
  have hA' : IsCappedSurface ν (Ψ '' compressed A e₁) Z :=
    ⟨isSmoothTwoSidedSurface_image_diffeomorph hB Ψ, hZ, ρ', hρ', hcap⟩
  refine ⟨_, Z, hA', ?_, lt_of_eq_of_lt
    (surfaceWeight_congr (Ψ.toHomeomorph.image (compressed A e₁))).symm hlt⟩
  rw [← hcomp]
  obtain ⟨r, hr, hrtube⟩ := h.exists_retraction
  set inner := {p ∈ e₂.source | ‖p.1‖ < 1}
  have hin : ∀ p ∈ e₂.source, ‖p.1‖ < 1 → ∀ hC : e₂ p ∈ (tubeCentre ν)ᶜ,
      r ⟨e₂ p, hC⟩ ∉ j ⁻¹' A := by
    intro p hp hp1 hC hS
    by_cases hran : e₂ p ∈ range j
    · obtain ⟨y, hy⟩ := hran
      have hry : r ⟨e₂ p, hC⟩ = y := by
        rw [← hr y (hy ▸ hC)]
        exact congrArg r (Subtype.ext hy.symm)
      rw [hry, mem_preimage, hy] at hS
      exact hp1.ne ((he₂.mem_iff p hp).1 hS)
    · rw [h.range_eq, mem_compl_iff, not_not] at hran
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hq⟩ := hran
      have hw0 : w ≠ 0 := fun h0 =>
        hC (hq ▸ (mem_tubeCentre_iff h.isOpenEmbedding).2 h0)
      have hj : j (r ⟨e₂ p, hC⟩) = ν (z, (‖w‖ : ℂ)⁻¹ * w) := by
        rw [← hrtube z w (hq ▸ hC) (mem_ball_zero_iff.1 hw).le]
        exact congrArg (fun x => j (r x)) (Subtype.ext hq.symm)
      exact disjoint_left.1 hoff hS
        ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simp [hw0])⟩, hj.symm⟩
  have hins : inner ⊆ e₂.source := fun p hp => hp.1
  have hinner : inner = ball 0 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    ext p
    simp only [inner, he₂.source_eq, mem_ofPred_eq, mem_prod, mem_ball_zero_iff]
    exact ⟨fun hp => ⟨hp.2, hp.1.2⟩, fun hp => ⟨⟨hp.1.trans one_lt_two, hp.2⟩, hp.1⟩⟩
  have hXo : IsOpen (e₂ '' inner) :=
    e₂.isOpen_image_of_subset_source (hinner ▸ isOpen_ball.prod isOpen_Ioo) hins
  have hXsc : IsSimplyConnected (e₂ '' inner) := by
    have : ContractibleSpace inner := by
      rw [hinner]
      exact ((convex_ball _ _).prod (convex_Ioo _ _)).contractibleSpace
        ⟨(0, 0), by simp⟩
    exact (e₂.homeomorphOfImageSubsetSource hins rfl).toHomotopyEquiv.simplyConnectedSpace_iff.1
      inferInstance
  have hXcon : IsConnected (e₂ '' inner) := by
    refine IsConnected.image ?_ e₂ (e₂.continuousOn.mono hins)
    rw [hinner]
    exact ((convex_ball _ _).prod (convex_Ioo _ _)).isConnected ⟨(0, 0), by simp⟩
  obtain ⟨L', hside', -⟩ := exists_labelling_compressed_sidesNear h.isEmbedding
    h.notMem_tubeCentre hr (fun _ => Iff.rfl) he₂ hρ0 hρ1
    (fun p hp hp1 => by
      have hx := houter₁ p hp hp1
      rw [he₂e, hfix _ (Or.inr hx), h.range_eq]
      exact fun hmem => disjoint_left.1 hXT hx
        (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hmem))
    hin (isPathConnected_diff_core h.isOpenEmbedding hXo hXcon) L hside
    fun a ha haX η hη p w hw => smul_eq_of_shadow h.isOpenEmbedding h.isEmbedding
      h.notMem_tubeCentre hr (fun z u hu => h.tube_mem_range z hu)
      (fun z u hu h1 => hrtube z u hu h1.le) hXo hXsc
      (by rintro _ ⟨p, hp, rfl⟩ hC; exact hin p hp.1 hp.2 hC)
      (fun y hy hS => disjoint_left.1 hoff hS
        (image_mono (Set.prod_mono Subset.rfl sphere_subset_closedBall) hy))
      hadj hmer L ha haX hη p hw
  exact ⟨L', hside'⟩

end IsTubeExterior

end Manifold3.CyclicSurgery

end
