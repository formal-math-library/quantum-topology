/-
The points of the tuples that are given by a chart family of a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity

/-!
# Motions of tuples in coordinates

An unordered tuple of different points of a surface is given by coordinates of its points, and by a
chart family of the symmetric product. The difference of two tuples in the coordinates of the points
is at most a multiple of the difference in the chart family.

## Main result

* `FloerAnalysis.NearbyStrips.exists_norm_sub_le_of_mk_eq`
-/

open Filter FloerAnalysis.GenericCurves FloerAnalysis.TR Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {Tα Tβ : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **The motion of the points of a tuple** is bounded by the motion in a chart family. -/
theorem exists_norm_sub_le_of_mk_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {P : Fin g → ℂ → S}
    {z₀ : Fin g → ℂ} (hP : ∀ i, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P i) (z₀ i))
    (hP' : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) (z₀ i)))
    (hi : Function.Injective fun i => P i (z₀ i)) {q₀ : (ℝ × ℝ) × (Fin g → ℂ)} (hq₀ : q₀ ∈ V)
    (h0 : Φ q₀ = SymmetricProductSpace.mk fun i => P i (z₀ i)) :
    ∃ K : ℝ, ∀ᶠ a : (((ℝ × ℝ) × (Fin g → ℂ)) × ((ℝ × ℝ) × (Fin g → ℂ))) ×
        (Fin g → ℂ) × (Fin g → ℂ) in 𝓝 ((q₀, q₀), z₀, z₀),
      Φ a.1.1 = SymmetricProductSpace.mk (fun i => P i (a.2.1 i)) →
        Φ a.1.2 = SymmetricProductSpace.mk (fun i => P i (a.2.2 i)) →
          ‖a.2.1 - a.2.2‖ ≤ K * ‖a.1.1 - a.1.2‖ := by
  have h1 (i : Fin g) : ∃ K : ℝ, ∀ᶠ a : (((ℝ × ℝ) × (Fin g → ℂ)) × ((ℝ × ℝ) × (Fin g → ℂ))) ×
        (Fin g → ℂ) × (Fin g → ℂ) in 𝓝 ((q₀, q₀), z₀, z₀),
      Φ a.1.1 = SymmetricProductSpace.mk (fun i => P i (a.2.1 i)) →
        Φ a.1.2 = SymmetricProductSpace.mk (fun i => P i (a.2.2 i)) →
          ‖a.2.1 i - a.2.2 i‖ ≤ K * ‖a.1.1 - a.1.2‖ := by
    let p := P i (z₀ i)
    let φ := chartAt ℂ p
    have hp : p ∈ φ.source := mem_chart_source ℂ p
    obtain ⟨r, hr, hc, hs⟩ := exists_mem_onePoint (φ := φ)
      (s := SymmetricProductSpace.mk fun i => P i (z₀ i)) (p := p)
      (nodup_points_mk.2 hi) (mem_points_mk.2 ⟨i, rfl⟩) hp
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas p
    obtain ⟨K, t, ht, hK⟩ := ((contDiffAt_coordinate h hφ hc hq₀ (h0 ▸ hs)).of_le (m := 1)
      (by simp)).exists_lipschitzOnWith
    have h2 : ContDiffAt ℝ ∞ (fun z => φ (P i z)) (z₀ i) := by
      have h3 := (contMDiffAt_iff.1 (hP i)).2
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h3
      exact h3
    obtain ⟨D, hD, hDi⟩ : ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (fun z => φ (P i z)) D (z₀ i) ∧
        Function.Injective D := by
      obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) (z₀ i) D :=
        ⟨_, ((hP i).mdifferentiableAt (by simp)).hasMFDerivAt⟩
      have h3 : HasFDerivWithinAt (𝕜 := ℝ) (fun z => φ (P i z)) D (range 𝓘(ℝ, ℂ)) (z₀ i) := hD.2
      rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h3
      have h4 := hP' i
      rw [hD.mfderiv] at h4
      exact ⟨D, h3.fderiv ▸ h2.hasStrictFDerivAt (by simp), h4⟩
    obtain ⟨C, hC⟩ := (hD.isTheta_sub (LinearMap.isClosedEmbedding_of_injective (𝕜 := ℝ)
      (f := D.toLinearMap) (LinearMap.ker_eq_bot.2 hDi)).isInducing).isBigO_symm.bound
    have h3 : ∀ᶠ z : Fin g → ℂ in 𝓝 z₀, coordinate φ (φ p) r
        (SymmetricProductSpace.mk fun i => P i (z i)) = φ (P i (z i)) - φ p := by
      have h4 (i : Fin g) : ContinuousAt (fun z : Fin g → ℂ => P i (z i)) z₀ :=
        ContinuousAt.comp (f := fun z : Fin g → ℂ => z i) (hP i).continuousAt
          (continuous_apply i).continuousAt
      have h5 : ContinuousAt (fun z : Fin g → ℂ =>
          SymmetricProductSpace.mk fun i => P i (z i)) z₀ :=
        SymmetricProductSpace.mk.continuous.continuousAt.comp (continuousAt_pi.2 h4)
      have h6 : ContinuousAt (fun z : Fin g → ℂ => φ (P i (z i)) - φ p) z₀ :=
        (ContinuousAt.comp (g := φ) (f := fun z : Fin g → ℂ => P i (z i)) (φ.continuousAt hp)
          (h4 i)).sub continuousAt_const
      filter_upwards [h5.eventually_mem ((isOpen_onePoint hc).mem_nhds hs),
        (h4 i).eventually_mem (φ.open_source.mem_nhds hp), h6.norm.eventually_lt continuousAt_const
          (by simpa [p] using hr)] with z h7 h8 h9
      exact coordinate_eq_of_mem h7 (mem_points_mk.2 ⟨i, rfl⟩) h8 h9
    refine ⟨|C| * K, ?_⟩
    have h4 : Tendsto (fun a : (((ℝ × ℝ) × (Fin g → ℂ)) × ((ℝ × ℝ) × (Fin g → ℂ))) ×
        (Fin g → ℂ) × (Fin g → ℂ) => (a.2.1 i, a.2.2 i)) (𝓝 ((q₀, q₀), z₀, z₀))
        (𝓝 (z₀ i, z₀ i)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [continuousAt_fst.fst.eventually_mem ht, continuousAt_fst.snd.eventually_mem ht,
      continuousAt_snd.fst.eventually h3, continuousAt_snd.snd.eventually h3, h4.eventually hC]
      with a e1 e2 e3 e4 e5 e6 e7
    have e8 := hK.dist_le_mul _ e1 _ e2
    rw [dist_eq_norm, dist_eq_norm, e6, e7, e3, e4, sub_sub_sub_cancel_right] at e8
    refine e5.trans ((mul_le_mul (le_abs_self C) e8 (norm_nonneg _) (abs_nonneg C)).trans_eq ?_)
    rw [mul_assoc]
  choose K hK using h1
  refine ⟨∑ i, |K i|, ?_⟩
  filter_upwards [eventually_all.2 hK] with a ha h2 h3
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (ha i h2 h3).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))) (norm_nonneg _)

end FloerAnalysis.NearbyStrips
