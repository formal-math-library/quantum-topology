/-
Crossings of a level by small times, and the growth of a second function along them.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossings by small times

A function of the time and a parameter whose derivative in the time does not vanish takes its
value again at a small time for every nearby parameter.  Along these crossings a second function
changes, to first order, by the two by two minor of the derivatives divided by the derivative of
the first in the time: only differentiability at the one point is needed.

## Main results

* `FarFloer.Signs.eventually_exists_small_time`: the crossings.
* `FarFloer.Signs.exists_small_time_lt`: the growth of the second function.
-/

open Set Filter Topology

namespace FarFloer.Signs

/-- A function continuous in time near a point where its time derivative is not zero takes the
value again at a small time for every nearby parameter. -/
theorem eventually_exists_small_time {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ → ℝ} {z₀ : Z}
    {s : ℝ} (hd : HasDerivAt (f z₀) s 0) (hs : s ≠ 0) {η : ℝ} (hη : 0 < η)
    (hz : ∀ τ, |τ| < η → ContinuousAt (fun z => f z τ) z₀)
    (hτ : ∀ᶠ z in 𝓝 z₀, ContinuousOn (f z) (Ioo (-η) η)) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ z in 𝓝 z₀, ∃ τ, |τ| < μ ∧ f z τ = f z₀ 0 := by
  have hsign : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (f z₀) 0 t * s := by
    have := ((hasDerivAt_iff_tendsto_slope.1 hd).mul_const s).eventually
      (eventually_gt_nhds (mul_self_pos.2 hs))
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsign
  set t := min (δ / 2) (min (η / 2) (μ / 2)) with ht
  have ht0 : 0 < t := lt_min (half_pos hδ) (lt_min (half_pos hη) (half_pos hμ))
  have htδ : t < δ := by have := min_le_left (δ / 2) (min (η / 2) (μ / 2)); linarith
  have htη : t < η := by
    have := (min_le_right (δ / 2) _).trans (min_le_left (η / 2) (μ / 2)); linarith
  have htμ : t < μ := by
    have := (min_le_right (δ / 2) _).trans (min_le_right (η / 2) (μ / 2)); linarith
  have hp : 0 < (f z₀ t - f z₀ 0) * s ∧ (f z₀ (-t) - f z₀ 0) * s < 0 := by
    have h1 : 0 < slope (f z₀) 0 t * s :=
      hball ⟨by simpa [abs_of_pos ht0] using htδ, ht0.ne'⟩
    have h2 : 0 < slope (f z₀) 0 (-t) * s :=
      hball ⟨by simpa [abs_of_pos ht0] using htδ, (neg_neg_of_pos ht0).ne⟩
    simp only [slope_def_field, sub_zero, div_mul_eq_mul_div] at h1 h2
    constructor
    · exact (div_pos_iff_of_pos_right ht0).1 h1
    · by_contra hle
      rw [not_lt] at hle
      exact absurd h2 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hle (by linarith)))
  have e1 : ∀ᶠ z in 𝓝 z₀, 0 < (f z t - f z₀ 0) * s :=
    (((hz t (by rwa [abs_of_pos ht0])).sub continuousAt_const).mul continuousAt_const).eventually
      (eventually_gt_nhds hp.1)
  have e2 : ∀ᶠ z in 𝓝 z₀, (f z (-t) - f z₀ 0) * s < 0 :=
    (((hz (-t) (by rwa [abs_neg, abs_of_pos ht0])).sub continuousAt_const).mul
      continuousAt_const).eventually (eventually_lt_nhds hp.2)
  filter_upwards [e1, e2, hτ] with z h1 h2 hc
  obtain ⟨τ, hτm, hτ0⟩ := intermediate_value_Icc (f := fun τ => (f z τ - f z₀ 0) * s)
    (show -t ≤ t by linarith) (((hc.mono fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).sub
      continuousOn_const).mul continuousOn_const) ⟨h2.le, h1.le⟩
  refine ⟨τ, abs_lt.2 ⟨by linarith [hτm.1], by linarith [hτm.2]⟩, ?_⟩
  have := (mul_eq_zero.1 hτ0).resolve_right hs
  linarith

/-- **Growth along the crossings.**  Just to the right of `t₀` the level of `F` is met at small
times at which `G` exceeds its value, when the minor of the derivatives has the sign of the time
derivative of `F`. -/
theorem exists_small_time_lt {F G : ℝ × ℝ → ℝ} {L M : ℝ × ℝ →L[ℝ] ℝ} {t₀ η : ℝ}
    (hF : HasFDerivAt F L (0, t₀)) (hG : HasFDerivAt G M (0, t₀)) (hη : 0 < η)
    (hc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun τ => F (τ, t)) (Ioo (-η) η))
    (hdet : 0 < (L (1, 0) * M (0, 1) - L (0, 1) * M (1, 0)) * L (1, 0)) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ t in 𝓝[>] t₀, ∃ τ, |τ| < μ ∧ F (τ, t) = F (0, t₀) ∧ G (0, t₀) < G (τ, t) := by
  set l₁ := L (1, 0) with hl₁
  set l₂ := L (0, 1) with hl₂
  set m₁ := M (1, 0) with hm₁
  set m₂ := M (0, 1) with hm₂
  have hl : l₁ ≠ 0 := fun h => by simp [h] at hdet
  set k := -(l₂ / l₁) with hk
  set q := m₁ * k + m₂ with hq
  have hq0 : 0 < q := by
    have e : q * (l₁ * l₁) = (l₁ * m₂ - l₂ * m₁) * l₁ := by
      rw [hq, hk]; field_simp; ring
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hl)).1 (e ▸ hdet)
  set ε := q / (4 * (|m₁| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεm : |m₁| * ε ≤ q / 4 := by
    rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg m₁]
  set C := |k| + ε + 1 with hC
  set c := min (|l₁| * ε / 2) (q / 4) / C with hcd
  have hCpos : 0 < C := by positivity
  have hc0 : 0 < c := div_pos (lt_min (by positivity) (by positivity)) hCpos
  have hcC : c * C = min (|l₁| * ε / 2) (q / 4) := div_mul_cancel₀ _ hCpos.ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hF.isLittleO.def hc0).and (hG.isLittleO.def hc0))
  have hb : ∀ᶠ t in 𝓝[>] t₀, t - t₀ < min δ (min η μ) / C := by
    refine nhdsWithin_le_nhds ((continuous_id.sub continuous_const).continuousAt.eventually_lt
      continuousAt_const ?_)
    simp only [Pi.sub_apply, id, sub_self]
    exact div_pos (lt_min hδ (lt_min hη hμ)) hCpos
  filter_upwards [hb, self_mem_nhdsWithin, nhdsWithin_le_nhds hc] with t ht htt hct
  set e := t - t₀ with he
  have he0 : 0 < e := sub_pos.2 htt
  have hCe : C * e < min δ (min η μ) := by
    rwa [lt_div_iff₀ hCpos, mul_comm] at ht
  obtain ⟨hCδ, hCη, hCμ⟩ : C * e < δ ∧ C * e < η ∧ C * e < μ := by
    simp only [lt_min_iff] at hCe
    exact hCe
  have hτC : ∀ θ, |θ| ≤ ε → |(k + θ) * e| ≤ C * e := fun θ hθ => by
    rw [abs_mul, abs_of_pos he0]
    exact mul_le_mul_of_nonneg_right ((abs_add_le k θ).trans (by rw [hC]; linarith)) he0.le
  have est : ∀ θ, |θ| ≤ ε →
      |F ((k + θ) * e, t) - F (0, t₀) - θ * l₁ * e| ≤ c * C * e ∧
        |G ((k + θ) * e, t) - G (0, t₀) - (q + θ * m₁) * e| ≤ c * C * e := fun θ hθ => by
    have hz : (((k + θ) * e, t) - ((0 : ℝ), t₀)) = ((k + θ) * e) • ((1 : ℝ), (0 : ℝ)) +
        e • ((0 : ℝ), (1 : ℝ)) := by
      simp [he]
    have hn : ‖(((k + θ) * e, t) - ((0 : ℝ), t₀))‖ ≤ C * e := by
      simp only [Prod.mk_sub_mk, sub_zero, Prod.norm_def, Real.norm_eq_abs]
      refine max_le (hτC θ hθ) ?_
      rw [← he, abs_of_pos he0]
      exact le_mul_of_one_le_left he0.le (by rw [hC]; linarith [abs_nonneg k])
    obtain ⟨h1, h2⟩ := hball (y := ((k + θ) * e, t))
      (by rw [dist_eq_norm]; exact hn.trans_lt hCδ)
    rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hz] at h1 h2
    rw [← hl₁, ← hl₂] at h1
    rw [← hm₁, ← hm₂] at h2
    have hb : c * ‖(((k + θ) * e, t) - ((0 : ℝ), t₀))‖ ≤ c * C * e := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hc0.le
    constructor
    · refine le_trans (le_of_eq (congrArg abs ?_)) ((Real.norm_eq_abs _ ▸ h1).trans hb)
      rw [hk]; field_simp; ring
    · refine le_trans (le_of_eq (congrArg abs ?_)) ((Real.norm_eq_abs _ ▸ h2).trans hb)
      rw [hq]; ring
  have hcl : c * C * e ≤ |l₁| * ε / 2 * e :=
    mul_le_mul_of_nonneg_right (hcC ▸ min_le_left _ _) he0.le
  have hcq : c * C * e ≤ q / 4 * e :=
    mul_le_mul_of_nonneg_right (hcC ▸ min_le_right _ _) he0.le
  -- the two sides of the crossing
  let f := fun θ => (F ((k + θ) * e, t) - F (0, t₀)) * l₁
  have hside : f (-ε) ≤ 0 ∧ 0 ≤ f ε := by
    have hll : |l₁| * |l₁| = l₁ * l₁ := abs_mul_abs_self l₁
    have hbig : |l₁| * (c * C * e) ≤ ε * (l₁ * l₁) * e := by
      calc |l₁| * (c * C * e) ≤ |l₁| * (|l₁| * ε / 2 * e) :=
            mul_le_mul_of_nonneg_left hcl (abs_nonneg _)
        _ = ε * (l₁ * l₁) * e / 2 := by rw [← hll]; ring
        _ ≤ ε * (l₁ * l₁) * e := by
          linarith [mul_nonneg (mul_nonneg hε0.le (mul_self_nonneg l₁)) he0.le]
    have hkey : ∀ θ, |θ| ≤ ε → |f θ - θ * (l₁ * l₁) * e| ≤ |l₁| * (c * C * e) := fun θ hθ => by
      rw [show f θ - θ * (l₁ * l₁) * e =
        l₁ * (F ((k + θ) * e, t) - F (0, t₀) - θ * l₁ * e) by simp only [f]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (est θ hθ).1 (abs_nonneg _)
    have h1 := abs_le.1 (hkey (-ε) (by rw [abs_neg, abs_of_pos hε0]))
    have h2 := abs_le.1 (hkey ε (by rw [abs_of_pos hε0]))
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (f := f) (show -ε ≤ ε by linarith)
    (((hct.comp ((continuous_const.add continuous_id).mul continuous_const).continuousOn
      fun θ hθ => abs_lt.1 ((hτC θ (abs_le.2 hθ)).trans_lt hCη)).sub continuousOn_const).mul
        continuousOn_const) ⟨hside.1, hside.2⟩
  have hθ' : |θ| ≤ ε := abs_le.2 hθ
  refine ⟨(k + θ) * e, (hτC θ hθ').trans_lt hCμ,
    sub_eq_zero.1 ((mul_eq_zero.1 hθ0).resolve_right hl), ?_⟩
  have hg := (abs_le.1 (est θ hθ').2).1
  have hθm : -(q / 4) ≤ θ * m₁ := (abs_le.1 (show |θ * m₁| ≤ q / 4 by
    rw [abs_mul, mul_comm]; exact (mul_le_mul_of_nonneg_left hθ' (abs_nonneg _)).trans hεm)).1
  have := mul_le_mul_of_nonneg_right hθm he0.le
  nlinarith [mul_pos hq0 he0]

end FarFloer.Signs
