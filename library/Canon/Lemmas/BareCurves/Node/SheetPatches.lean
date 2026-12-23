/-
Lemmas only: parametrisations of a sheet near the boundary.
-/
import Canon.Lemmas.BareCurves.Node.SheetCharts

/-!
# Parametrisations of the sheets near the boundary

## Main result

* `BareCurves.HasSheets.exists_patch`: another coordinate of the disc, real on the real line, is the
  inverse of a parametrisation of the sheet by a half disc.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The local inverse of a coordinate that respects the upper half plane. -/
private theorem exists_inverse {τ : ℂ → ℂ} {a : ℂ} (ha : a.im = 0)
    (hτ : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ τ b) (hd : (fderiv ℝ τ a).det ≠ 0)
    (him : ∀ᶠ b in 𝓝 a, ∃ c > 0, (τ b).im = c * b.im) {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    ∃ δ > 0, ∃ g : ℂ → ℂ, g 0 = a ∧ ContDiffOn ℝ ∞ g (ball 0 δ) ∧ ∀ ζ ∈ ball 0 δ,
      map g (𝓝 ζ) = 𝓝 (g ζ) ∧ g ζ ∈ N ∧ τ (g ζ) = τ a + ζ ∧ ∃ c > 0, (g ζ).im = c * ζ.im := by
  have hF := hτ.self_of_nhds.hasStrictFDerivAt (by simp)
  rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd] at hF
  set e := (fderiv ℝ τ a).toContinuousLinearEquivOfDetNeZero hd
  have h1 := Series.eventually_contDiffAt_localInverse hτ hF
  have h2 : hF.localInverse τ e a (τ a) = a := hF.localInverse_apply_image
  let Φ := hF.toOpenPartialHomeomorph τ
  have h3 : Tendsto (hF.localInverse τ e a) (𝓝 (τ a)) (𝓝 a) := hF.localInverse_tendsto
  have h4 : ∀ᶠ y in 𝓝 (τ a), y ∈ Φ.target :=
    Φ.open_target.mem_nhds hF.image_mem_toOpenPartialHomeomorph_target
  have h5 : Tendsto (fun ζ => τ a + ζ) (𝓝 0) (𝓝 (τ a)) :=
    (continuous_const.add continuous_id).tendsto' 0 (τ a) (add_zero _)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h5.eventually
    (h1.and (h4.and (h3.eventually ((eventually_mem_set.2 hN).and him)))))
  have hτa : (τ a).im = 0 := by
    obtain ⟨c, -, h⟩ := him.self_of_nhds
    rw [h, ha, mul_zero]
  refine ⟨δ, hδ, fun ζ => hF.localInverse τ e a (τ a + ζ), by simp only [add_zero, h2],
    fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · exact ((h6 ζ hζ).1.comp ζ (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
  · obtain ⟨-, h7, h8, c, hc, h9⟩ := h6 ζ hζ
    have h10 : τ (hF.localInverse τ e a (τ a + ζ)) = τ a + ζ := Φ.right_inv h7
    refine ⟨?_, h8, h10, c⁻¹, inv_pos.2 hc, ?_⟩
    · have h11 : map (fun ζ => τ a + ζ) (𝓝 ζ) = 𝓝 (τ a + ζ) :=
        (Homeomorph.addLeft (τ a)).map_nhds_eq ζ
      have h12 := Φ.symm.map_nhds_eq h7
      rw [← h11, map_map] at h12
      exact h12
    · rw [h10, Complex.add_im, hτa, zero_add] at h9
      rw [h9, inv_mul_cancel_left₀ hc.ne']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- **Parametrisations of a sheet near the boundary**, from a coordinate `τ` of the disc. -/
theorem HasSheets.exists_patch (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) {a : ℂ} (ha : a ∈ Ω) (hb : κ k a ∈ (𝓡∂ 2).boundary S) {τ : ℂ → ℂ}
    (hτ : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ τ b) (hd : (fderiv ℝ τ a).det ≠ 0)
    (him : ∀ᶠ b in 𝓝 a, ∃ c > 0, (τ b).im = c * b.im) {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    (τ a).im = 0 ∧ ∃ δ > 0, ∃ θ : ℂ → S, θ 0 = κ k a ∧
      IsOpenEmbedding (fun ζ : halfBall 0 δ => θ ζ) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ θ (halfBall 0 δ) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) θ (halfBall 0 δ) 0) ∧
      ∀ ζ ∈ halfBall 0 δ, (θ ζ ∈ (𝓡∂ 2).boundary S ↔ ζ.im = 0) ∧
        ∃ b ∈ Ω, b ∈ N ∧ θ ζ = κ k b ∧ τ b = τ a + ζ := by
  have hΩ : Ω = halfDisc 2 := h.domain.resolve_right fun h0 => by
    rw [h.mem_boundary_iff k a ha, h0, isOpen_ball.interior_eq, ← h0] at hb
    exact hb ha
  subst hΩ
  have hbd (b : ℂ) (hb : b ∈ halfDisc 2) : κ k b ∈ (𝓡∂ 2).boundary S ↔ b.im = 0 := by
    rw [h.mem_boundary_iff k b hb, Series.interior_halfDisc]
    exact ⟨fun h0 => le_antisymm (not_lt.1 fun h1 => h0 ⟨h1, mem_ball_zero_iff.2 hb.2⟩) hb.1,
      fun h0 h1 => (ne_of_gt h1.1) h0⟩
  obtain ⟨δ, hδ, g, hg0, hgs, hg⟩ := exists_inverse ((hbd a ha).1 hb) hτ hd him
    (inter_mem hN (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha.2)))
  have h1 : halfBall 0 δ = {ζ | 0 ≤ ζ.im} ∩ ball 0 δ := by
    ext ζ
    simp [halfBall]
  have h2 (ζ : ℂ) (hζ : ζ ∈ ball 0 δ) : g ζ ∈ halfDisc 2 ↔ 0 ≤ ζ.im := by
    obtain ⟨-, h3, -, c, hc, h4⟩ := hg ζ hζ
    rw [halfDisc, mem_ofPred_eq, h4, mul_nonneg_iff_of_pos_left hc]
    exact and_iff_left (mem_ball_zero_iff.1 h3.2)
  have h3 (ζ : ℂ) (hζ : ζ ∈ halfBall 0 δ) : ζ ∈ ball 0 δ ∧ g ζ ∈ halfDisc 2 := by
    rw [h1] at hζ
    exact ⟨hζ.2, (h2 ζ hζ.2).2 hζ.1⟩
  have hθ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => κ k (g ζ)) (halfBall 0 δ) :=
    (h.contMDiffOn k).comp (hgs.contMDiffOn.mono fun ζ hζ => (h3 ζ hζ).1) fun ζ hζ => (h3 ζ hζ).2
  have hinj : InjOn (fun ζ => κ k (g ζ)) (halfBall 0 δ) := fun ζ hζ ζ' hζ' he => by
    have h4 : g ζ = g ζ' := by
      rw [← h.apply_zero k _ (h3 ζ hζ).2, ← h.apply_zero k _ (h3 ζ' hζ').2]
      exact congrArg (fun p => φ t₀ (u p) 0) he
    have h5 := (hg ζ (h3 ζ hζ).1).2.2.1
    rw [h4, (hg ζ' (h3 ζ' hζ').1).2.2.1] at h5
    exact (add_left_cancel h5).symm
  have hτa : (τ a).im = 0 := by
    obtain ⟨c, -, h4⟩ := him.self_of_nhds
    rw [h4, (hbd a ha).1 hb, mul_zero]
  refine ⟨hτa, δ, hδ, fun ζ => κ k (g ζ), congrArg (κ k) hg0, ?_, hθ, ?_, fun ζ hζ => ⟨?_, ?_⟩⟩
  · refine .of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hθ.continuousOn) (injOn_iff_injective.1 hinj)
      (isOpenMap_iff_nhds_le.2 fun ζ => ?_)
    have h4 : 𝓝[halfBall 0 δ] (ζ : ℂ) = 𝓝[g ⁻¹' halfDisc 2] (ζ : ℂ) := by
      refine nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_)
      filter_upwards [isOpen_ball.mem_nhds (h3 ζ ζ.2).1] with ζ' hζ'
      rw [h1, mem_preimage, h2 ζ' hζ']
      exact and_iff_left hζ'
    have h5 : map g (𝓝[halfBall 0 δ] (ζ : ℂ)) = 𝓝[halfDisc 2] (g ζ) := by
      rw [h4, nhdsWithin, map_inf_principal_preimage, (hg ζ (h3 ζ ζ.2).1).1, nhdsWithin]
    rw [← h.map_nhdsWithin k (h3 ζ ζ.2).2, ← h5, nhdsWithin_eq_map_subtype_coe ζ.2, map_map,
      map_map]
    exact le_rfl
  · have h4 : UniqueDiffWithinAt ℝ (halfBall 0 δ) 0 := by
      rw [h1]
      refine UniqueDiffOn.inter (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_) isOpen_ball 0
        ⟨Complex.zero_im.ge, mem_ball_self hδ⟩
      rw [Complex.interior_setOfPred_le_im]
      exact ⟨Complex.I, by simp⟩
    have h5 : (0 : ℂ) ∈ halfBall 0 δ := by simpa [halfBall] using hδ
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun ζ => κ k (g ζ)) (halfBall 0 δ) 0
    have h6 : HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun ζ => κ k (g ζ)) (halfBall 0 δ) 0 D :=
      ((hθ 0 h5).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => τ (φ t₀ (u p) 0)) (κ k (g 0))
    have h7 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => τ (φ t₀ (u p) 0)) (κ k (g 0)) L := by
      refine MDifferentiableAt.hasMFDerivAt (MDifferentiableAt.comp (g := τ) _ ?_
        ((h.contMDiffAt_apply_zero hu k (h3 0 h5).2).mdifferentiableAt (by simp)))
      rw [h.apply_zero k _ (h3 0 h5).2, hg0]
      exact (hτ.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
    have h8 : HasFDerivWithinAt (fun ζ => τ a + ζ) (L.comp D) (halfBall 0 δ) 0 := by
      refine (h7.comp_hasMFDerivWithinAt 0 h6).hasFDerivWithinAt.congr (fun ζ hζ => ?_) ?_
      · simp only [Function.comp_apply]
        rw [h.apply_zero k _ (h3 ζ hζ).2, (hg ζ (h3 ζ hζ).1).2.2.1]
      · simp only [Function.comp_apply]
        rw [h.apply_zero k _ (h3 0 h5).2, (hg 0 (h3 0 h5).1).2.2.1]
    have h9 := h4.eq h8 ((hasFDerivAt_id 0).const_add (τ a)).hasFDerivWithinAt
    exact Function.LeftInverse.injective (g := L) fun v => DFunLike.congr_fun h9 v
  · rw [hbd _ (h3 ζ hζ).2]
    obtain ⟨-, -, -, c, hc, h4⟩ := hg ζ (h3 ζ hζ).1
    rw [h4, mul_eq_zero, or_iff_right hc.ne']
  · obtain ⟨-, h4, h5, -⟩ := hg ζ (h3 ζ hζ).1
    exact ⟨g ζ, (h3 ζ hζ).2, h4.1, rfl, h5⟩

end BareCurves
