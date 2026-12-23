/-
Changes of coordinates that keep the radial field.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Changes of radial coordinates

A map of `P × F` that carries the radial field `(t, y) ↦ (0, y)` to itself is near `P × 0` of the
form `(t, y) ↦ (τ t, A t y)` with linear maps `A t`.

## Main result

* `RadialField.eq_linear`.
-/

open Set Filter Metric
open scoped Topology

namespace RadialField

variable {P F P' F' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- A map that carries the radial field to the radial field is linear across the subspace. -/
theorem eq_linear {χ : P × F → P' × F'} {s : P}
    (hχ : ∀ᶠ x in 𝓝 (s, (0 : F)), DifferentiableAt ℝ χ x)
    (h : ∀ᶠ x in 𝓝 (s, (0 : F)), fderiv ℝ χ x (0, x.2) = (0, (χ x).2)) :
    ∀ᶠ x in 𝓝 (s, (0 : F)), χ x = ((χ (x.1, 0)).1, (fderiv ℝ χ (x.1, 0) (0, x.2)).2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hχ.and h)
  filter_upwards [ball_mem_nhds _ (half_pos hε)] with ⟨t, y⟩ hx
  have hmem : ∀ r ∈ Ico (0 : ℝ) 2, (t, r • y) ∈ ball (s, (0 : F)) ε := fun r hr => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hx ⊢
    refine ⟨hx.1.trans (half_lt_self hε), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    nlinarith [hx.2, norm_nonneg y, hr.2]
  have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (t, r • y)) ((0 : P), y) r := fun r =>
    (hasDerivAt_const r t).prodMk (((hasDerivAt_id r).smul_const y).congr_deriv (one_smul ℝ y))
  have hc : ∀ r ∈ Ico (0 : ℝ) 2, HasDerivAt (fun r : ℝ => χ (t, r • y))
      (fderiv ℝ χ (t, r • y) (0, y)) r := fun r hr =>
    (hball _ (hmem r hr)).1.hasFDerivAt.comp_hasDerivAt r (hl r)
  have h1 : ∀ r ∈ Ico (0 : ℝ) 2, HasDerivAt (fun r : ℝ => (χ (t, r • y)).1)
      (fderiv ℝ χ (t, r • y) (0, y)).1 r := fun r hr =>
    (ContinuousLinearMap.fst ℝ P' F').hasFDerivAt.comp_hasDerivAt r (hc r hr)
  have h2 : ∀ r ∈ Ico (0 : ℝ) 2, HasDerivAt (fun r : ℝ => (χ (t, r • y)).2)
      (fderiv ℝ χ (t, r • y) (0, y)).2 r := fun r hr =>
    (ContinuousLinearMap.snd ℝ P' F').hasFDerivAt.comp_hasDerivAt r (hc r hr)
  -- the derivative along the ray
  have hr : ∀ r ∈ Ico (0 : ℝ) 2, r • fderiv ℝ χ (t, r • y) (0, y) = (0, (χ (t, r • y)).2) :=
    fun r hr => by
      have := (hball _ (hmem r hr)).2
      rwa [show ((0 : P), (t, r • y).2) = r • (0, y) by simp, map_smul] at this
  have hconst : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivAt
      (fun r : ℝ => ((χ (t, r • y)).1, r⁻¹ • (χ (t, r • y)).2)) 0 r := fun r hr0 => by
    have hr' := hr r (Ioo_subset_Ico_self hr0)
    have e1 : (fderiv ℝ χ (t, r • y) (0, y)).1 = 0 :=
      (smul_eq_zero.1 (congrArg Prod.fst hr')).resolve_left hr0.1.ne'
    have e2 : r • (fderiv ℝ χ (t, r • y) (0, y)).2 = (χ (t, r • y)).2 := congrArg Prod.snd hr'
    refine ((h1 r (Ioo_subset_Ico_self hr0)).prodMk ((hasDerivAt_inv hr0.1.ne').smul
      (h2 r (Ioo_subset_Ico_self hr0)))).congr_deriv (Prod.ext e1 ?_)
    simp only [Prod.snd_zero]
    rw [← e2, smul_smul, ← add_smul]
    have := hr0.1.ne'
    rw [show r⁻¹ + -(r ^ 2)⁻¹ * r = 0 by field_simp; ring, zero_smul]
  have heq : ∀ r ∈ Ioo (0 : ℝ) 2, ((χ (t, r • y)).1, r⁻¹ • (χ (t, r • y)).2) = χ (t, y) :=
    fun r hr0 => by
      have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hconst r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hconst r hr).deriv) hr0 (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 by norm_num)
      simpa using this
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 2 := by norm_num
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 2 := Ioo_mem_nhdsGT two_pos
  refine Prod.ext ?_ ?_
  · have := (h1 0 h0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_smul] at this
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun r hr =>
      (congrArg Prod.fst (heq r hr)).symm)) this
  · have hz : (χ (t, 0)).2 = 0 := by simpa using (congrArg Prod.snd (hr 0 h0)).symm
    have := (h2 0 h0).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, hz, sub_zero] at this
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun r hr =>
      (congrArg Prod.snd (heq r hr)).symm)) this

end RadialField
