/-
The constants of a chart of a half disc for a small depth.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfChart

/-!
# The constants of a chart of a half disc

For a small depth `τ` the band of the depth `θ τ` fits left of the step of the bend, the
perpendicular leaves at a depth between `θ τ` and `τ`, and everything is as close to the circle, or
as far from the band, as wanted.

## Main results

* `DefectTQFT.FRS.exists_forall_halfChart`: the charts.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- For a small depth there are charts with room for the band and the perpendicular. -/
theorem exists_forall_halfChart {c : Plane} (hc : c 0 = 0) {rb r₀ r₁ R θ σ : ℝ} (hrb : 0 < rb)
    (hrb₁ : rb < r₁) (hr₀ : r₀ < r₁) (hR : r₁ < R) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hσ : σ ^ 2 = 1)
    {L₀ L κ : ℝ} (hL₀ : 0 < L₀) (hL : 0 < L) (hκ0 : 0 < κ) {S : ℝ → ℝ → ℝ}
    (hSs : ContDiff ℝ ∞ (uncurry S)) (hSd : ∀ t, StrictMono (fun y => S y t) ∧
      ∀ y, ∃ d > (0 : ℝ), HasDerivAt (fun y => S y t) d y)
    (hSnonneg : ∀ y t, 0 ≤ y → S y t = y) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ H : HalfChart c r₁ σ, H.left = L ∧ H.shear = S ∧
      2 * r₁ * H.reach ≤ τ ∧ θ * τ < 2 * r₁ * H.v₁ ∧ H.slope * (H.w - H.v₁) = L₀ + 1 ∧
      2 * H.shift < κ ∧ max r₀ 0 ^ 2 < r₁ ^ 2 * (1 - 16 * H.shift) ∧
      (1 + rb / r₁) * (1 + 16 * H.reach ^ 2) * (1 + H.shift) < 2 ∧
      τ ^ 2 + r₁ ^ 2 * (1 + 8 * H.shift) ^ 2 + 32 * H.shift * r₁ ^ 2 < R ^ 2 ∧
      (1 + rb / r₁) / 2 * (1 + (H.reach * (2 + 1 / ((1 - rb / r₁) / 2))) ^ 2) < 1 ∧
      θ * τ / (2 * r₁) * (1 + (H.reach * (2 + 1 / ((1 - rb / r₁) / 2))) ^ 2) < H.v₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hr : 0 < r₁ := hrb.trans hrb₁
  -- the margins
  set θ₁ := θ + (1 - θ) / 4 with hθ₁
  set θ₂ := θ + (1 - θ) / 2 with hθ₂
  set θ₃ := θ + 3 * (1 - θ) / 4 with hθ₃
  set bm := (1 - rb / r₁) / 2 with hbm
  set bM := (1 + rb / r₁) / 2 with hbM
  have hq : rb / r₁ < 1 := (div_lt_one hr).2 hrb₁
  have hq0 : 0 < rb / r₁ := div_pos hrb hr
  have hbm0 : 0 < bm := by simp only [hbm]; linarith
  clear_value θ₁ θ₂ θ₃ bm bM
  obtain ⟨τ₀, hτ₀, hsmall⟩ : ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      θ * (1 + (τ / (2 * r₁) * (2 + 1 / bm)) ^ 2) < θ₁ ∧
      bM * (1 + (τ / (2 * r₁) * (2 + 1 / bm)) ^ 2) < 1 ∧
      (1 + rb / r₁) * (1 + 16 * (τ / (2 * r₁)) ^ 2) < 2 ∧ τ ^ 2 + r₁ ^ 2 < R ^ 2 := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), θ * (1 + (τ / (2 * r₁) * (2 + 1 / bm)) ^ 2) < θ₁ ∧
        bM * (1 + (τ / (2 * r₁) * (2 + 1 / bm)) ^ 2) < 1 ∧
        (1 + rb / r₁) * (1 + 16 * (τ / (2 * r₁)) ^ 2) < 2 ∧ τ ^ 2 + r₁ ^ 2 < R ^ 2 := by
      refine ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_)))
      · simp [hθ₁]; linarith
      · simp [hbM]; linarith
      · simp; linarith
      · simpa using pow_lt_pow_left₀ hR hr.le two_ne_zero
    obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨τ₀, hτ₀, fun τ hτ => hball τ (by simp [abs_of_pos hτ.1, hτ.2])⟩
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := hsmall τ hτ
  set k := τ / (2 * r₁) with hk
  clear_value k
  have hk0 : 0 < k := by
    rw [hk]
    exact div_pos hτ.1 (by linarith)
  have hkτ : 2 * r₁ * k = τ := by simp only [hk]; field_simp
  set v₁ := θ₁ * k with hv₁def
  set v₂ := θ₂ * k with hv₂def
  set w := θ₃ * k with hwdef
  have hv₁ : 0 < v₁ := mul_pos (by simp only [hθ₁]; linarith) hk0
  have h12 : v₁ < v₂ := by
    simp only [hv₁def, hv₂def, hθ₁, hθ₂]
    exact mul_lt_mul_of_pos_right (by linarith) hk0
  have h2w : v₂ < w := by
    simp only [hwdef, hv₂def, hθ₂, hθ₃]
    exact mul_lt_mul_of_pos_right (by linarith) hk0
  have hθv : θ * k < v₁ := mul_lt_mul_of_pos_right (by simp only [hθ₁]; linarith) hk0
  set α := (L₀ + 1) / (w - v₁) with hα
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hαv : α * (w - v₁) = L₀ + 1 := div_mul_cancel₀ _ (by linarith)
  set d := min ((1 - θ) * k / 16) (1 / (8 * α)) with hd
  have hd0 : 0 < d := lt_min (by nlinarith) (by positivity)
  have hd1 : d ≤ (1 - θ) * k / 16 := min_le_left _ _
  have hd2 : α * d ≤ 1 / 8 := by
    have : d ≤ 1 / (8 * α) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  clear_value v₁ v₂ w α d
  obtain ⟨δ, hδ0, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ : ∃ δ > 0, 100 * δ < v₂ - v₁ ∧
      12 * δ < 1 ∧ 3 * δ < v₁ ∧ 2 * δ < κ ∧ δ < d ∧ 3 * δ < (1 - θ) * k / 8 ∧
      (1 + rb / r₁) * (1 + 16 * k ^ 2) * (1 + δ) < 2 ∧
      τ ^ 2 + r₁ ^ 2 * (1 + 8 * δ) ^ 2 + 32 * δ * r₁ ^ 2 < R ^ 2 ∧
      max r₀ 0 ^ 2 < r₁ ^ 2 * (1 - 16 * δ) := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 100 * δ < v₂ - v₁ ∧
        12 * δ < 1 ∧ 3 * δ < v₁ ∧ 2 * δ < κ ∧ δ < d ∧ 3 * δ < (1 - θ) * k / 8 ∧
        (1 + rb / r₁) * (1 + 16 * k ^ 2) * (1 + δ) < 2 ∧
        τ ^ 2 + r₁ ^ 2 * (1 + 8 * δ) ^ 2 + 32 * δ * r₁ ^ 2 < R ^ 2 ∧
        max r₀ 0 ^ 2 < r₁ ^ 2 * (1 - 16 * δ) := by
      refine ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_).and
        (continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop)) ?_))))))))
      · simpa using h12
      · simp
      · simpa using hv₁
      · simpa using hκ0
      · simpa using hd0
      · simp; nlinarith
      · simpa using hk₃
      · simpa using hk₄
      · simpa using pow_lt_pow_left₀ (max_lt hr₀ hr) (le_max_right _ _) two_ne_zero
    obtain ⟨δ, h1, h2⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨δ, h2, h1⟩
  have hreach : w + 2 * d + 3 * δ < k := by
    have h1 : θ₃ * k + (1 - θ) * k / 4 = k := by simp only [hθ₃]; ring
    linarith
  have hv₁θ : θ * τ < 2 * r₁ * v₁ := by
    rw [← hkτ]
    linarith [mul_lt_mul_of_pos_left hθv (mul_pos two_pos hr)]
  have hlast : θ * τ / (2 * r₁) * (1 + (k * (2 + 1 / bm)) ^ 2) < v₁ := by
    rw [mul_div_assoc, ← hk, mul_right_comm, hv₁def]
    exact mul_lt_mul_of_pos_right hk₁ hk0
  exact ⟨⟨L, k, v₁, v₂, w, d, α, δ, S, hc, hr, hσ,
    ⟨hv₁, h12, h2w, hα0, hδ0, e₁.le, e₂.le, e₃⟩, hL, e₅, hd2, hreach, hSs, hSd, hSnonneg⟩,
    rfl, rfl, hkτ.le, hv₁θ, hαv, e₄, e₉, e₇, e₈, hk₂, hlast⟩

end DefectTQFT.FRS

end
