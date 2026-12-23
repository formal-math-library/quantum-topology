import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart

/-!
# Meridian charts of discs already off the edge

The argument for the meridian chart of a null circle uses the compactness of the edge only to
push the singular disc off it. For a disc that meets the edge only in its rim no compactness is
needed, so the chart can be found inside any open set about such a disc.

## Main results

* `Canon.Chartwise.exists_meridianChart_of_pos`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A circle embedded in the regular zero set of a function that is the rim of a singular disc on
whose interior the function is positive is the rim of a meridian chart. -/
theorem exists_meridianChart_of_pos [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {a : ℂ → N} {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a {z | ‖z‖ ∈ Ioo r R})
    (hinj : InjOn a {z | ‖z‖ ∈ Ioo r R})
    (hleft : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v)
    (ha0 : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (a z) = 0) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z, ‖z‖ < 1 → 0 < h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → F z = a z) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ e.source, (0 < h (e p) ↔ ‖p.1‖ < 1) ∧ (h (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = a '' sphere 0 1 := by
  obtain ⟨δ, hδ, β, hβsrc, hβa, hβh, hβ, hβ'⟩ := exists_bandChart hh hreg
    (r' := (1 + r) / 2) (R' := (1 + R) / 2) (by linarith) (by linarith) ha hinj hleft ha0
  have hband : ∀ z : ℂ, ‖z‖ = 1 → ‖z‖ ∈ Ioo ((1 + r) / 2) ((1 + R) / 2) := fun z hz =>
    hz ▸ ⟨by linarith, by linarith⟩
  obtain ⟨ε₀, hε₀, hrim⟩ := exists_rimChart hh hreg (by linarith) hβsrc hβh hβ hβ'
    hF hF0 fun z hz => ⟨hβsrc.superset ⟨hband z hz, by simpa using hδ⟩,
      by rw [hF1 z hz, hβa z (hband z hz)]⟩
  obtain ⟨ε₁, hε₁, hmove⟩ := exists_tubeMove hδ
  set ε := min ε₀ ε₁ / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ hε₁)
  obtain ⟨e₀, c, he, he', hesrc, hcl, hcband, hess, hhigh, hce, hcd⟩ :=
    hrim ε hε ((half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_left _ _))
  obtain ⟨T, ⟨K, hK, hKband, hfix⟩, hT⟩ :=
    hcl.exists_motion_annulus (by linarith) (by linarith) (by linarith) hcband hess
  obtain ⟨g, C, hC, hCband, hgfix, hgc, hgflat, hgpos⟩ :=
    hmove ε hε ((half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_right _ _)) T hK hKband
      (hcl.periodic.compact_of_continuous one_ne_zero hcl.contDiff.continuous)
      (range_subset_iff.2 hcband) hfix
  have hCsrc : C ⊆ β.source := hCband.trans hβsrc.superset
  obtain ⟨G, hG, hGfix⟩ := exists_diffeomorph_supported β hβ hβ' g hC hCsrc hgfix
  have hgsrc : ∀ p ∈ β.source, g p ∈ β.source := fun p hp => by
    by_cases h : g p ∈ C
    · exact hCsrc h
    · rwa [show g p = p from g.injective (hgfix _ h)]
  have hGh : ∀ y ∈ β.target, h (G y) = (g (β.symm y)).2 ∧ (β.symm y).2 = h y := fun y hy => by
    have h1 := β.map_target hy
    have h2 : G y = β (g (β.symm y)) := by
      conv_lhs => rw [← β.right_inv hy]
      exact hG _ h1
    refine ⟨by rw [h2, hβh _ (hgsrc _ h1)], ?_⟩
    rw [← hβh _ h1, β.right_inv hy]
  let e₁ := e₀.transHomeomorph G.toHomeomorph
  have he₁ : ∀ p, e₁ p = G (e₀ p) := fun p => rfl
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ t, circleMap 0 1 (2 * π * t) = z := fun z hz => by
    obtain ⟨θ, hθ⟩ := (range_circleMap 0 1).superset
      (mem_sphere_zero_iff_norm.2 (hz.trans abs_one.symm) : z ∈ sphere (0 : ℂ) |(1 : ℝ)|)
    exact ⟨θ / (2 * π), by rw [← hθ]; congr 1; field_simp⟩
  have hrimval : ∀ t, G (e₀ (circleMap 0 1 (2 * π * t), 0)) = β (T.invFun 1 (c t), 0) := fun t => by
    rw [(hce t).2, hG _ (hce t).1, hgc _ (mem_range_self t)]
  have hs₁ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ e₁.source := by
    exact (G.contMDiff.comp_contMDiffOn he).congr fun p hp => rfl
  have hs₁' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₁.symm e₁.target := by
    exact (he'.comp G.symm.contMDiff.contMDiffOn fun y hy => hy).congr fun y hy => rfl
  have hin₁ : ∀ z, ‖z‖ < 1 → 0 < h (e₁ (z, 0)) := fun z hz => by
    rw [he₁]
    by_cases hy : e₀ (z, 0) ∈ β.target
    · obtain ⟨h1, h2⟩ := hGh _ hy
      rw [h1]
      exact hgpos _ (h2 ▸ hhigh z hz)
    · rw [hGfix _ fun ⟨p, hp, hpy⟩ => hy (hpy ▸ β.map_source (hCsrc hp))]
      exact hε.trans (hhigh z hz)
  have h0₁ : ∀ z, ‖z‖ = 1 → h (e₁ (z, 0)) = 0 := fun z hz => by
    obtain ⟨t, rfl⟩ := hcirc z hz
    have hmem : (T.invFun 1 (c t), (0 : ℝ)) ∈ β.source := by
      rw [← hgc _ (mem_range_self t)]
      exact hgsrc _ (hce t).1
    rw [he₁, hrimval, hβh _ hmem]
  have hne₁ : ∀ z, ‖z‖ = 1 → fderiv ℝ (fun w => h (e₁ (w, 0))) z ≠ 0 := fun z hz => by
    obtain ⟨t, rfl⟩ := hcirc z hz
    have h1 : (fun w => h (e₁ (w, 0))) =ᶠ[𝓝 (circleMap 0 1 (2 * π * t))]
        fun w => h (e₀ (w, 0)) - ε := by
      have hmem : e₀ (circleMap 0 1 (2 * π * t), 0) ∈ β.target :=
        (hce t).2 ▸ β.map_source (hce t).1
      have hcont : ContinuousAt (fun w => e₀ (w, 0)) (circleMap 0 1 (2 * π * t)) :=
        ContinuousAt.comp (g := e₀) (e₀.continuousAt (hesrc ⟨by simp, rfl⟩))
          (continuousAt_id.prodMk continuousAt_const)
      have hβc : Tendsto (fun w => β.symm (e₀ (w, 0))) (𝓝 (circleMap 0 1 (2 * π * t)))
          (𝓝 (c t, ε)) := by
        have h2 := (ContinuousAt.comp (g := β.symm) (f := fun w => e₀ (w, (0 : ℝ)))
            (β.symm.continuousAt hmem) hcont).tendsto
        rwa [Function.comp_apply, (hce t).2, β.left_inv (hce t).1] at h2
      filter_upwards [hcont.eventually_mem (β.open_target.mem_nhds hmem),
        hβc.eventually (hgflat _ (mem_range_self t))] with w hw hw'
      obtain ⟨h2, h3⟩ := hGh _ hw
      rw [he₁, h2, hw', h3]
    rw [h1.fderiv_eq, fderiv_sub_const]
    exact hcd _ hz
  obtain ⟨e, hes, hes', hsrc, hsides, -, -, hrimeq⟩ :=
    exists_straightened_chart hh hs₁ hs₁' hesrc hin₁ h0₁ hne₁
  refine ⟨e, hes, hes', hsrc, hsides, hrimeq.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := hcirc z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨w, hw, hwt⟩ := hT.superset (mem_range_self t)
    refine ⟨w, hw, ?_⟩
    change a w = e₁ _
    rw [he₁, hrimval, ← hwt, T.left_inv, hβa w (hband w (mem_sphere_zero_iff_norm.1 hw))]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hT.subset (mem_image_of_mem _ hw)
    refine ⟨circleMap 0 1 (2 * π * t), by simp, ?_⟩
    change e₁ _ = _
    rw [he₁, hrimval, ht, T.left_inv, hβa w (hband w (mem_sphere_zero_iff_norm.1 hw))]

end Canon.Chartwise

end
