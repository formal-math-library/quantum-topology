/-
Limits of weighted configuration integrals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction

/-!
# Dominated limits of configuration integrals

Bounded continuous weights converging at configurations of distinct points with the bulk points
off the boundary may be passed to the limit under the configuration integral.

* `BVBFV.configurationIntegral_add`: the integral of a sum of two forms.
* `BVBFV.tendsto_configurationIntegral_mul`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The integral of a sum of two integrable forms. -/
theorem configurationIntegral_add
    {F F' : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) (hF' : IsConfigurationIntegrable oM oN F') :
    configurationIntegral oM oN (fun x y w => F x y w + F' x y w) =
      configurationIntegral oM oN F + configurationIntegral oM oN F' := by
  have h := (configurationIntegral_finsetSum (oM := oM) (oN := oN) (Finset.univ : Finset Bool)
    (fun b => cond b F F') fun b _ => by cases b <;> assumption).2
  simpa using h

/-- **Dominated limits.** Uniformly bounded continuous weights converging at configurations of
distinct points with interior bulk points may be passed to the limit. -/
theorem tendsto_configurationIntegral_mul
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) {γ : Type*} {l : Filter γ} [l.IsCountablyGenerated]
    {χ : γ → (Fin k → M) × (Fin m → N) → ℝ} {χ₀ : (Fin k → M) × (Fin m → N) → ℝ}
    (hχ : ∀ᶠ a in l, Continuous (χ a)) {R : ℝ} (hR : ∀ᶠ a in l, ∀ z, |χ a z| ≤ R)
    (hlim : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      Tendsto (fun a => χ a (x, y)) l (𝓝 (χ₀ (x, y)))) :
    Tendsto (fun a => configurationIntegral oM oN fun x y w => (χ a (x, y) : ℂ) * F x y w) l
      (𝓝 (configurationIntegral oM oN fun x y w => (χ₀ (x, y) : ℂ) * F x y w)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight n k m M N
  let f (ζ : (Fin k → M) × (Fin m → N) → ℝ) (ce : (Fin k → M) × (Fin m → N))
      (u : ConfigurationVector n k m) : ℂ :=
    ζ (configurationBulkPoint ce.1 u, configurationBoundaryPoint ce.2 u) *
      configurationIntegrand oM oN F ce.1 ce.2 u
  have hf : ∀ ζ c e, configurationIntegrand oM oN (fun x y w => (ζ (x, y) : ℂ) * F x y w) c e =
      f ζ (c, e) := fun ζ c e => funext fun u => mul_left_comm _ _ _
  have hnull : volume (⋃ v : Fin k, {u : ConfigurationVector n k m | u.1 v 0 = 0}) = 0 :=
    measure_iUnion_null fun v => volume_height_eq_zero v
  have hpt : ∀ ce : (Fin k → M) × (Fin m → N), ∀ᵐ u ∂(volume.restrict (configurationTarget
      (n := n) ce.1 ce.2)), Tendsto (fun a => f (χ a) ce u) l (𝓝 (f χ₀ ce u)) := fun ce => by
    filter_upwards [ae_restrict_mem measurableSet_target,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with u hu hu0
    refine Tendsto.mul ((Complex.continuous_ofReal.tendsto _).comp
      (hlim _ _ hu.2.2.1 hu.2.2.2 fun v => ?_)) tendsto_const_nhds
    have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (ce.1 v) (hu.1 v)
    rw [range_modelWithCornersEuclideanHalfSpace] at hnn
    exact isInteriorPoint_symm_of_pos (hu.1 v)
      (lt_of_le_of_ne hnn fun h0 => hu0 (mem_iUnion.2 ⟨v, h0.symm⟩))
  have hbd : ∀ (ζ : (Fin k → M) × (Fin m → N) → ℝ) ce u, (∀ z, |ζ z| ≤ R) →
      ‖f ζ ce u‖ ≤ |R| * ‖configurationIntegrand oM oN F ce.1 ce.2 u‖ := fun ζ ce u h => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((h _).trans (le_abs_self R)) (norm_nonneg _)
  have hint : ∀ a, Continuous (χ a) → IsConfigurationIntegrable oM oN fun x y w =>
      (χ a (x, y) : ℂ) * F x y w := fun a ha => hF.mul_continuous ha
  have hint₀ : IsConfigurationIntegrable oM oN fun x y w => (χ₀ (x, y) : ℂ) * F x y w := by
    obtain ⟨a, ha, hχa⟩ := exists_seq_forall_of_frequently (hχ.and hR).frequently
    refine ⟨hF.1.mul fun x y => (χ₀ (x, y) : ℂ), fun c e => ?_⟩
    rw [hf]
    have hlim₀ := (hpt (c, e)).mono fun u hu => hu.comp ha
    refine ((hF.2 c e).norm.const_mul |R|).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun j => ?_) hlim₀) (hlim₀.mono fun u hu =>
        le_of_tendsto hu.norm (Eventually.of_forall fun j => hbd _ _ u (hχa j).2))
    have := ((hint (a j) (hχa j).1).2 c e).1
    rwa [hf] at this
  rw [configurationIntegral_eq_sum hint₀ hS]
  refine Tendsto.congr' (f₁ := fun a => ∑ ce ∈ S, ∫ u in configurationTarget ce.1 ce.2,
    f (χ a) ce u) ?_ (tendsto_finsetSum _ fun ce _ => ?_)
  · filter_upwards [hχ] with a ha
    simp only [configurationIntegral_eq_sum (hint a ha) hS, hf]
  rw [hf]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => |R| * ‖configurationIntegrand oM oN F ce.1 ce.2 u‖) ?_
    (hR.mono fun a ha => Eventually.of_forall fun u => hbd _ ce u ha)
    ((hF.2 ce.1 ce.2).norm.const_mul _) (hpt ce)
  filter_upwards [hχ] with a ha
  have := ((hint a ha).2 ce.1 ce.2).1
  rwa [hf] at this

end BVBFV
