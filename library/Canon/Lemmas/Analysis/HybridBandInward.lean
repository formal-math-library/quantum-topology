/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.HybridBand
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Inward directions of a convex set and bands with a common edge

A direction `v` at a point `y` of a convex set `C` is *strictly inward* if a positive multiple
of it leads from `y` to an interior point of `C`.  This file proves what the hybrids of two bands
with a common edge (`HybridBand.exists_forall_injOn_hybrid`) need about such directions, for
bands in a convex set whose common edge lies outside the interior: if one of the bands crosses
the edge in a strictly inward direction, all convex combinations of the derivatives of the two
bands along the edge are injective.  The other band may be tangent to the boundary at the edge.

## Main statements

* `HybridBand.eventually_mem_interior_of_hasDerivWithinAt`: a curve which leaves a point of the
  closure of `C` in a strictly inward direction enters the interior.
* `HybridBand.mem_interior_of_hasDerivWithinAt_neg`: a curve in the closure of `C` cannot leave
  a point outside the interior in the direction opposite to a strictly inward one.
* `HybridBand.exists_pos_add_smul_mem_interior`: the sum of a strictly inward direction and a
  nonnegative multiple of the velocity of a curve in `C` is strictly inward.
* `HybridBand.add_smul_notMem_interior`: the tangent line of a curve in `C` outside the interior
  contains no strictly inward direction.
* `HybridBand.injective_combo_fderivWithin_of_inward`: the combinations of the derivatives.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HybridBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference quotients at `0` of a curve with a derivative from the right at `0` tend to
this derivative. -/
theorem tendsto_inv_smul_sub {q : ℝ → E} {v : E} (hq : HasDerivWithinAt q v (Ici 0) 0) :
    Tendsto (fun δ : ℝ => δ⁻¹ • (q δ - q 0)) (𝓝[>] 0) (𝓝 v) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 hq
  rw [Ici_sdiff_left] at h
  refine h.congr fun δ => ?_
  rw [slope_def_module, sub_zero]

/-- A curve which leaves a point `y` of the closure of a convex set `C` in the direction of an
interior point `z`, that is with derivative `z - y` from the right, runs in the interior of `C`
for small positive times. -/
theorem eventually_mem_interior_of_hasDerivWithinAt {C : Set E} (hC : Convex ℝ C) {q : ℝ → E}
    {y z : E} (hy : y ∈ closure C) (hz : z ∈ interior C)
    (hq : HasDerivWithinAt q (z - y) (Ici 0) 0) (hq0 : q 0 = y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ ∈ interior C := by
  have h1 : Tendsto (fun δ : ℝ => y + δ⁻¹ • (q δ - y)) (𝓝[>] 0) (𝓝 z) := by
    have := (tendsto_inv_smul_sub hq).const_add y
    rw [hq0] at this
    simpa using this
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [h1.eventually (isOpen_interior.mem_nhds hz), h2] with δ hδ hδ1
  have := hC.combo_interior_closure_mem_interior hδ hy hδ1.1 (sub_nonneg.2 hδ1.2)
    (by ring : δ + (1 - δ) = 1)
  convert this using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ hδ1.1.ne', one_smul]
  module

/-- A curve in the closure of a convex set `C` which leaves a point `y` in the direction
opposite to that of an interior point `z`, that is with derivative `-(z - y)` from the right,
forces `y` to be an interior point. -/
theorem mem_interior_of_hasDerivWithinAt_neg {C : Set E} (hC : Convex ℝ C) {q : ℝ → E}
    {y z : E} (hz : z ∈ interior C) (hq : HasDerivWithinAt q (-(z - y)) (Ici 0) 0)
    (hq0 : q 0 = y) (hqC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ ∈ closure C) : y ∈ interior C := by
  have h1 : Tendsto (fun δ : ℝ => y - δ⁻¹ • (q δ - y)) (𝓝[>] 0) (𝓝 z) := by
    have := (tendsto_inv_smul_sub hq).const_sub y
    rw [hq0] at this
    simpa using this
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ0, hδC⟩ := (h1.eventually (isOpen_interior.mem_nhds hz) |>.and
    (h2.and hqC)).exists
  have h1δ : 0 < 1 + δ := by linarith
  have := hC.combo_interior_closure_mem_interior hδ hδC (a := δ / (1 + δ)) (b := 1 / (1 + δ))
    (by positivity) (by positivity) (by rw [← add_div, add_comm, div_self h1δ.ne'])
  convert this using 1
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

/-- Adding the velocity of a curve in a convex set to an inward direction gives an inward
direction: if a curve in the closure of the convex set `C` starts at `y` with the derivative `v`
from the right, and `z` is an interior point of `C`, then for every `l ≥ 0` some positive
multiple of `l • v + (z - y)` leads from `y` to an interior point of `C`. -/
theorem exists_pos_add_smul_mem_interior {C : Set E} (hC : Convex ℝ C) {q : ℝ → E} {y z v : E}
    (hz : z ∈ interior C) (hq : HasDerivWithinAt q v (Ici 0) 0) (hq0 : q 0 = y)
    (hqC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ ∈ closure C) {l : ℝ} (hl : 0 ≤ l) :
    ∃ h : ℝ, 0 < h ∧ y + h • (l • v + (z - y)) ∈ interior C := by
  rcases hl.eq_or_lt with rfl | hl
  · exact ⟨1, one_pos, by simpa using hz⟩
  set sfun : ℝ → ℝ := fun θ => l * θ / (1 - θ) with hsfun
  have hθ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hs0 : Tendsto sfun (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt sfun 0 :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (by norm_num)
      have h0 : sfun 0 = 0 := by simp [hsfun]
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hθ] with θ hθ
      have : 0 < 1 - θ := by linarith [hθ.2]
      exact div_pos (mul_pos hl hθ.1) this
  have h1 := (tendsto_inv_smul_sub hq).comp hs0
  rw [hq0] at h1
  have h2 : Tendsto (fun θ : ℝ => z + l • (v - (sfun θ)⁻¹ • (q (sfun θ) - y))) (𝓝[>] 0)
      (𝓝 z) := by
    have := ((tendsto_const_nhds (x := v)).sub h1).const_smul l |>.const_add z
    simpa using this
  obtain ⟨θ, hθz, hθ01, hθC⟩ := (h2.eventually (isOpen_interior.mem_nhds hz) |>.and
    (hθ.and (hs0.eventually hqC))).exists
  refine ⟨θ, hθ01.1, ?_⟩
  have h1θ : 0 < 1 - θ := by linarith [hθ01.2]
  have hc : θ * l * (sfun θ)⁻¹ = 1 - θ := by
    have hθne : θ ≠ 0 := hθ01.1.ne'
    have hlne : l ≠ 0 := hl.ne'
    have h1θne : 1 - θ ≠ 0 := h1θ.ne'
    simp only [hsfun]
    field_simp
  have := hC.combo_interior_closure_mem_interior hθz hθC hθ01.1 h1θ.le
    (by ring : θ + (1 - θ) = 1)
  convert this using 1
  generalize (sfun θ)⁻¹ = c at hc
  generalize q (sfun θ) = w
  match_scalars
  · linear_combination -hc
  · ring
  · ring
  · linear_combination hc

/-- The tangent line of a curve which stays in the closure of a convex set `C` but outside its
interior does not enter the interior: no multiple of the velocity of the curve at the time `t`
leads from the point at the time `t` to an interior point of `C`.  The time `t` may be an end of
the interval `[c, d]` of the curve. -/
theorem add_smul_notMem_interior {C : Set E} (hC : Convex ℝ C) {γ : ℝ → E} {c d t : ℝ}
    (hcd : c < d) (ht : t ∈ Icc c d) (hγC : ∀ t' ∈ Icc c d, γ t' ∈ closure C)
    (hγi : ∀ t' ∈ Icc c d, γ t' ∉ interior C) {τ : E} (hγ : HasDerivWithinAt γ τ (Icc c d) t)
    (κ : ℝ) : γ t + κ • τ ∉ interior C := by
  intro hz
  -- the curve run from `t` at the speed `ς`, as long as it stays in `[c, d]`
  have key : ∀ ς : ℝ, ((0 < ς ∧ t < d) ∨ (ς < 0 ∧ c < t)) →
      HasDerivWithinAt (fun δ : ℝ => γ (t + ς * δ)) (ς • τ) (Ici 0) 0 ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), t + ς * δ ∈ Icc c d := by
    intro ς hς
    obtain ⟨δ₀, hδ₀, hmaps⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧
        MapsTo (fun δ : ℝ => t + ς * δ) (Icc 0 δ₀) (Icc c d) := by
      rcases hς with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(d - t) / ς, div_pos (sub_pos.2 h2) h1, fun δ hδ => ⟨?_, ?_⟩⟩
        · have := mul_nonneg h1.le hδ.1
          linarith [ht.1]
        · have := mul_le_mul_of_nonneg_left hδ.2 h1.le
          rw [mul_div_cancel₀ _ h1.ne'] at this
          linarith
      · refine ⟨(t - c) / (-ς), div_pos (sub_pos.2 h2) (neg_pos.2 h1), fun δ hδ => ⟨?_, ?_⟩⟩
        · have := mul_le_mul_of_nonneg_left hδ.2 (neg_nonneg.2 h1.le)
          rw [mul_div_cancel₀ _ (neg_pos.2 h1).ne'] at this
          linarith
        · have := mul_nonneg (neg_nonneg.2 h1.le) hδ.1
          linarith [ht.2]
    constructor
    · have hℓ : HasDerivWithinAt (fun δ : ℝ => t + ς * δ) ς (Icc 0 δ₀) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ς).const_add t).hasDerivWithinAt
      have hγ' : HasDerivWithinAt γ τ (Icc c d) (t + ς * 0) := by simpa using hγ
      exact (hγ'.scomp 0 hℓ hmaps).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ₀)
    · filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ using hmaps (Ioc_subset_Icc_self hδ)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hz
    exact hγi t ht hz
  by_cases hadm : (0 < κ ∧ t < d) ∨ (κ < 0 ∧ c < t)
  · obtain ⟨hd, hev⟩ := key κ hadm
    have hd' : HasDerivWithinAt (fun δ : ℝ => γ (t + κ * δ)) (γ t + κ • τ - γ t) (Ici 0) 0 := by
      simpa using hd
    have hin := eventually_mem_interior_of_hasDerivWithinAt hC (hγC t ht) hz hd' (by simp)
    obtain ⟨δ, h1, h2⟩ := (hin.and hev).exists
    exact hγi _ h2 h1
  · have hadm' : (0 < -κ ∧ t < d) ∨ (-κ < 0 ∧ c < t) := by
      rcases lt_or_gt_of_ne hκ0 with h | h
      · left
        refine ⟨neg_pos.2 h, ?_⟩
        by_contra hh
        have : ¬ c < t := fun h' => hadm (Or.inr ⟨h, h'⟩)
        have h1 : t = c := le_antisymm (not_lt.1 this) ht.1
        have h2 : d ≤ t := not_lt.1 hh
        linarith
      · right
        refine ⟨neg_lt_zero.2 h, ?_⟩
        by_contra hh
        have : ¬ t < d := fun h' => hadm (Or.inl ⟨h, h'⟩)
        have h1 : d ≤ t := not_lt.1 this
        have h2 : t ≤ c := not_lt.1 hh
        linarith
    obtain ⟨hd, hev⟩ := key (-κ) hadm'
    have hd' : HasDerivWithinAt (fun δ : ℝ => γ (t + -κ * δ)) (-(γ t + κ • τ - γ t)) (Ici 0)
        0 := by
      simpa using hd
    have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), γ (t + -κ * δ) ∈ closure C := by
      filter_upwards [hev] with δ hδ using hγC _ hδ
    exact hγi t ht (mem_interior_of_hasDerivWithinAt_neg hC hz hd' (by simp) hev')

/-- **Convex combinations of a band and an inward band with a common edge are immersed along the
edge.**  Let `F` and `N` be differentiable on the rectangle `[0, s₁] × [c, d]` and agree on the
edge `s = 0`.  Let `F` have values in the closure of a convex set `C`, and let the edge consist
of points outside the interior of `C`.  At a point `(0, t)` of the edge, let the derivative of
`F` be injective and let the velocity of `N` across the edge be strictly inward: a positive
multiple of it leads from `N (0, t)` to an interior point of `C`.  Then every convex combination
of the derivatives of `F` and `N` at `(0, t)` is injective. -/
theorem injective_combo_fderivWithin_of_inward {C : Set E} (hC : Convex ℝ C) {s₁ c d : ℝ}
    (hs₁ : 0 < s₁) (hcd : c < d) {F N : ℝ × ℝ → E}
    (hF : DifferentiableOn ℝ F (Icc 0 s₁ ×ˢ Icc c d))
    (hN : DifferentiableOn ℝ N (Icc 0 s₁ ×ˢ Icc c d))
    (hFC : ∀ p ∈ Icc 0 s₁ ×ˢ Icc c d, F p ∈ closure C)
    (h0 : ∀ t ∈ Icc c d, N (0, t) = F (0, t)) (hfr : ∀ t ∈ Icc c d, F (0, t) ∉ interior C)
    {t : ℝ} (ht : t ∈ Icc c d)
    (hFd : Injective (fderivWithin ℝ F (Icc 0 s₁ ×ˢ Icc c d) (0, t)))
    (hin : ∃ τ : ℝ, 0 < τ ∧
      N (0, t) + τ • fderivWithin ℝ N (Icc 0 s₁ ×ˢ Icc c d) (0, t) (1, 0) ∈ interior C)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - b) • fderivWithin ℝ F (Icc 0 s₁ ×ˢ Icc c d) (0, t) +
      b • fderivWithin ℝ N (Icc 0 s₁ ×ˢ Icc c d) (0, t)) := by
  set K₀ : Set (ℝ × ℝ) := Icc 0 s₁ ×ˢ Icc c d with hK₀
  set DF := fderivWithin ℝ F K₀ (0, t) with hDF
  set DN := fderivWithin ℝ N K₀ (0, t) with hDN
  have hQu : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
  have hKu : UniqueDiffOn ℝ K₀ := (uniqueDiffOn_Icc hs₁).prod hQu
  have hp : ((0 : ℝ), t) ∈ K₀ := ⟨⟨le_rfl, hs₁.le⟩, ht⟩
  -- the derivatives along the edge agree
  have hedge : ∀ y : ℝ, DN (0, y) = DF (0, y) := by
    intro y
    have h1 := fderivWithin_edge_apply_eq_zero (g := fun p => N p - F p) hs₁.le hQu ht
      ((hN _ hp).sub (hF _ hp)) (fun q hq => by simp [h0 q hq]) y
    rw [fderivWithin_fun_sub (hKu _ hp) (hN _ hp) (hF _ hp)] at h1
    exact sub_eq_zero.1 h1
  rcases hb.1.eq_or_lt with rfl | hb0
  · simpa using hFd
  -- the curve across the edge and the curve along the edge
  have hq1 : HasDerivWithinAt (fun δ : ℝ => F (δ, t)) (DF (1, 0)) (Ici 0) 0 := by
    have hι : HasDerivWithinAt (fun δ : ℝ => ((δ, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Icc 0 s₁) 0 :=
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t)).hasDerivWithinAt
    have hm : MapsTo (fun δ : ℝ => ((δ, t) : ℝ × ℝ)) (Icc 0 s₁) K₀ := fun δ hδ => ⟨hδ, ht⟩
    have := (hF _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hι hm
    exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs₁)
  have hq1C : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F (δ, t) ∈ closure C := by
    filter_upwards [Ioc_mem_nhdsGT hs₁] with δ hδ using hFC _ ⟨Ioc_subset_Icc_self hδ, ht⟩
  have hγ : HasDerivWithinAt (fun t' : ℝ => F (0, t')) (DF (0, 1)) (Icc c d) t := by
    have hι : HasDerivWithinAt (fun t' : ℝ => (((0 : ℝ), t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
        (Icc c d) t :=
      (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t)).hasDerivWithinAt
    have hm : MapsTo (fun t' : ℝ => (((0 : ℝ), t') : ℝ × ℝ)) (Icc c d) K₀ :=
      fun t' ht' => ⟨⟨le_rfl, hs₁.le⟩, ht'⟩
    exact (hF _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt t hι hm
  have hnot := add_smul_notMem_interior hC hcd ht
    (fun t' ht' => hFC _ ⟨⟨le_rfl, hs₁.le⟩, ht'⟩) hfr hγ
  -- the combination of the velocities across the edge is strictly inward
  obtain ⟨τ, hτ, hz⟩ := hin
  rw [h0 t ht] at hz
  obtain ⟨h, hh, hmem⟩ := exists_pos_add_smul_mem_interior hC hz hq1 rfl hq1C
    (l := τ * (1 - b) / b) (div_nonneg (mul_nonneg hτ.le (sub_nonneg.2 hb.2)) hb0.le)
  have hP : F (0, t) + (h * τ / b) • ((1 - b) • DF (1, 0) + b • DN (1, 0)) ∈ interior C := by
    convert hmem using 2
    match_scalars <;> field_simp
    ring
  -- injectivity
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hvec : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hv' : v.1 • ((1 - b) • DF (1, 0) + b • DN (1, 0)) + v.2 • DF (0, 1) = 0 := by
    rw [hvec] at hv
    simp only [add_apply, smul_apply, map_add, map_smul, hedge] at hv
    rw [← hv]
    module
  by_cases hv1 : v.1 = 0
  · rw [hv1, zero_smul, zero_add] at hv'
    have h01 : DF (0, 1) ≠ 0 := fun h => by
      have := hFd (h.trans (map_zero _).symm)
      simp at this
    have hv2 : v.2 = 0 := by
      rcases smul_eq_zero.1 hv' with h | h
      · exact h
      · exact absurd h h01
    exact Prod.ext hv1 hv2
  · exfalso
    have hPeq : (1 - b) • DF (1, 0) + b • DN (1, 0) = (-(v.2 / v.1)) • DF (0, 1) := by
      have h1 : v.1 • ((1 - b) • DF (1, 0) + b • DN (1, 0)) = -(v.2 • DF (0, 1)) :=
        eq_neg_of_add_eq_zero_left hv'
      have h2 := congrArg (fun w => (v.1)⁻¹ • w) h1
      simp only [smul_smul, inv_mul_cancel₀ hv1, one_smul, smul_neg] at h2
      rw [h2, neg_smul, div_eq_inv_mul]
    rw [hPeq, smul_smul] at hP
    exact hnot _ hP

end HybridBand
