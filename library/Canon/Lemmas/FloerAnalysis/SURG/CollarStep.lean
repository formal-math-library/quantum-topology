/-
The step across the collar of a circle of a surface and its map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Group

/-!
# The step across a collar

In band coordinates `(s, t)` the step is `1 - 2 t` for `0 < t < 1/2` and zero elsewhere.  It is
continuous off the core, where it drops by one, so its exponential is a continuous map to the
circle that is `1` on the core and outside the band.

## Main definitions

* `FloerAnalysis.Surgery.collarStep`: the step.
* `FloerAnalysis.Surgery.collarMap`: its exponential.

## Main results

* `FloerAnalysis.Surgery.continuousAt_collarStep`: continuity off the core.
* `FloerAnalysis.Surgery.collarStep_apply`: its value in the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

open scoped Classical in
/-- The step: `1 - 2 t` at the points `G (s, t)` with `0 < t < 1/2`, zero elsewhere. -/
def collarStep (G : ℝ × ℝ → S) (x : S) : ℝ :=
  if h : ∃ p : ℝ × ℝ, 0 < p.2 ∧ p.2 < 1 / 2 ∧ G p = x then 1 - 2 * h.choose.2 else 0

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The step vanishes off the open half collar. -/
theorem collarStep_eq_zero {x : S} (h : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 / 2 → G p ≠ x) :
    collarStep G x = 0 :=
  dif_neg fun ⟨p, h1, h2, h3⟩ => h p h1 h2 h3

/-- The step in band coordinates. -/
theorem collarStep_apply (hG : IsBand G) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    collarStep G (G p) = if 0 < p.2 then max 0 (1 - 2 * p.2) else 0 := by
  by_cases h : ∃ q : ℝ × ℝ, 0 < q.2 ∧ q.2 < 1 / 2 ∧ G q = G p
  · rw [collarStep, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨e, -⟩ := hG.injective h.choose p (abs_lt.2 ⟨by linarith, by linarith⟩) hp h3
    rw [e] at h1 h2 ⊢
    rw [if_pos h1, max_eq_right (by linarith)]
  · rw [collarStep, dif_neg h]
    split_ifs with h0
    · exact (max_eq_left (by by_contra! hlt; exact h ⟨p, h0, by linarith, rfl⟩)).symm
    · rfl

/-- The band coordinates carry the neighbourhoods of a point of the strip to those of its
image. -/
theorem map_nhds_band (hG : IsBand G) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    map G (𝓝 p) = 𝓝 (G p) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := hG.isLocalDiffeomorphAt p hp
  have e : G =ᶠ[𝓝 p] Φ := mem_of_superset (Φ.open_source.mem_nhds hpΦ) hΦ
  rw [map_congr e, hΦ hpΦ]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hpΦ

/-- The closed half collar is closed. -/
theorem isClosed_halfCollar [T2Space S] (hG : IsBand G) :
    IsClosed (G '' (univ ×ˢ Icc (0 : ℝ) (1 / 2))) := by
  have e : G '' (univ ×ˢ Icc (0 : ℝ) (1 / 2)) =
      G '' (Icc 0 (2 * π) ×ˢ Icc (0 : ℝ) (1 / 2)) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(toIcoMod Real.two_pi_pos 0 s, t), ⟨?_, ht⟩, ?_⟩
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      exact ⟨h.1, by linarith [h.2]⟩
    · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
      rw [zsmul_eq_mul] at h
      conv_rhs => rw [← h, hG.periodic_int]
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed

/-- Away from the closed half collar the step is zero. -/
theorem eventually_collarStep_eq_zero [T2Space S] (hG : IsBand G) {x : S}
    (hx : x ∉ G '' (univ ×ˢ Icc (0 : ℝ) (1 / 2))) : ∀ᶠ y in 𝓝 x, collarStep G y = 0 := by
  filter_upwards [(isClosed_halfCollar hG).isOpen_compl.mem_nhds hx] with y hy
  exact collarStep_eq_zero fun p h1 h2 hp => hy ⟨p, ⟨mem_univ _, h1.le, h2.le⟩, hp⟩

/-- **The step is continuous off the core.** -/
theorem continuousAt_collarStep [T2Space S] (hG : IsBand G) {x : S}
    (hx : ∀ s, G (s, 0) ≠ x) : ContinuousAt (collarStep G) x := by
  by_cases hb : x ∈ G '' (univ ×ˢ Icc (0 : ℝ) (1 / 2))
  · obtain ⟨p, ⟨-, h0, h1⟩, rfl⟩ := hb
    have hp : |p.2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hne : p.2 ≠ 0 := fun h => hx p.1 (by rw [← h])
    have hpos : 0 < p.2 := h0.lt_of_ne (Ne.symm hne)
    rw [ContinuousAt, ← map_nhds_band hG hp, tendsto_map'_iff, collarStep_apply hG hp,
      if_pos hpos]
    have hev : (fun q : ℝ × ℝ => max 0 (1 - 2 * q.2)) =ᶠ[𝓝 p] collarStep G ∘ G := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp), continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)]
        with q hq hq0
      rw [comp_apply, collarStep_apply hG hq, if_pos (show 0 < q.2 from hq0)]
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ => max 0 (1 - 2 * q.2)).tendsto p).congr' hev
  · exact continuousAt_const.congr ((eventually_collarStep_eq_zero hG hb).mono fun y hy => hy.symm)

/-- The exponential of the step is continuous. -/
theorem continuous_exp_collarStep [T2Space S] (hG : IsBand G) :
    Continuous fun x => Circle.exp (2 * π * collarStep G x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hc : ∃ s, G (s, 0) = x
  · obtain ⟨s, rfl⟩ := hc
    have hp : |((s, 0) : ℝ × ℝ).2| < 1 := by simp
    rw [ContinuousAt, ← map_nhds_band hG hp, tendsto_map'_iff, collarStep_apply hG hp,
      if_neg (lt_irrefl _), mul_zero, Circle.exp_zero]
    have hev : (fun q : ℝ × ℝ => Circle.exp (2 * π * (if 0 < q.2 then -(2 * q.2) else 0))) =ᶠ[𝓝 (s, 0)]
        (fun x => Circle.exp (2 * π * collarStep G x)) ∘ G := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp), (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show |((s, 0) : ℝ × ℝ).2| < 1 / 2 by simp))] with q hq hq2
      rw [comp_apply, collarStep_apply hG hq]
      split_ifs with h
      · rw [max_eq_right (by linarith [(abs_lt.1 (show |q.2| < 1 / 2 from hq2)).2]),
          show 2 * π * (1 - 2 * q.2) = 2 * π * -(2 * q.2) + 2 * π by ring,
          Circle.exp_add_two_pi]
      · rfl
    refine Tendsto.congr' hev ?_
    have hcont : Continuous fun q : ℝ × ℝ =>
        Circle.exp (2 * π * (if 0 < q.2 then -(2 * q.2) else 0)) := by
      have e : (fun q : ℝ × ℝ => Circle.exp (2 * π * (if 0 < q.2 then -(2 * q.2) else 0))) =
          fun q => Circle.exp (2 * π * min 0 (-(2 * q.2))) := funext fun q => by
        split_ifs with h
        · rw [min_eq_right (by linarith)]
        · rw [min_eq_left (by linarith [not_lt.1 h])]
      rw [e]
      fun_prop
    simpa using hcont.tendsto (s, 0)
  · exact (Circle.exp.continuous.continuousAt).comp
      (continuousAt_const.mul (continuousAt_collarStep hG fun s hs => hc ⟨s, hs⟩))

/-- The map to the circle of a collar. -/
def collarMap [T2Space S] (hG : IsBand G) : C(S, Circle) :=
  ⟨fun x => Circle.exp (2 * π * collarStep G x), continuous_exp_collarStep hG⟩

end FloerAnalysis.Surgery
