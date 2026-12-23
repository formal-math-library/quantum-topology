/-
A band in the share of its distance to an axis.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Cans
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.SlantFrame
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bands near their axes

Near the overcrossing arc the points of a band are `(u, -τ u)` for small shares `τ ≥ 0`, near the
undercrossing arc, sheared by a slant `χ`, `(-τ v, v - χ τ v)`.  In both cases the drop in height
from the arc is the same function of the share, with `c = 1` and `c = 1 - χ`.  Along the slanted
frame the level `A η - 2 v u` of the band grows strictly with the share.

## Main definitions

* `SkeinStructure.StateSurface.bandDrop`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.eventually_band_over`
* `SkeinStructure.StateSurface.BoxSystem.eventually_band_under`
* `SkeinStructure.StateSurface.level_lt`
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The drop in height from the axis at `v` to the point of the band at the share `τ`, in the
direction given by `c`. -/
def bandDrop (δ c v τ : ℝ) : ℝ :=
  δ * profile v - δ * profile (v * (1 + c * τ)) * (1 - 2 * τ / (1 + c * τ))

/-- On the axis nothing drops. -/
@[simp] theorem bandDrop_zero (δ c v : ℝ) : bandDrop δ c v 0 = 0 := by simp [bandDrop]

/-- At the end of the section the band is in the plane. -/
theorem bandDrop_of_end {δ c v τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) (h : 1 ≤ |v| * (1 + c * τ)) :
    bandDrop δ c v τ = δ * profile v := by
  rw [bandDrop, profile_eq_zero (u := v * (1 + c * τ))
    (by rwa [abs_mul, abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg hc hτ))])]
  ring

/-- The drop is continuous in the point and the share. -/
theorem continuousAt_bandDrop {δ : ℝ} {p : ℝ × ℝ × ℝ} (hp : 1 + p.1 * p.2.2 ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => bandDrop δ p.1 p.2.1 p.2.2) p := by
  have := contDiff_profile.continuous
  unfold bandDrop
  fun_prop (disch := exact hp)

/-- The drop is monotone in the share, and strictly so inside the band. -/
theorem bandDrop_le {δ c v τ τ' : ℝ} (hδ : 0 < δ) (hc : c ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ)
    (hττ : τ < τ') (hτ' : τ' ≤ 1 / 4) :
    bandDrop δ c v τ ≤ bandDrop δ c v τ' ∧
      (|v| * (1 + c * τ) < 1 → bandDrop δ c v τ < bandDrop δ c v τ') := by
  have h1 : 0 < 1 + c * τ := by nlinarith [hc.1]
  have h2 : 0 < 1 + c * τ' := by nlinarith [hc.1]
  have hh : δ * profile (v * (1 + c * τ')) ≤ δ * profile (v * (1 + c * τ)) :=
    mul_le_mul_of_nonneg_left (profile_le_of_abs_le (by
      rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hc.1]) (abs_nonneg v))) hδ.le
  have hq : 1 - 2 * τ' / (1 + c * τ') < 1 - 2 * τ / (1 + c * τ) := by
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ h1 h2]
    nlinarith
  have hq' : 0 ≤ 1 - 2 * τ' / (1 + c * τ') := by
    rw [sub_nonneg, div_le_one h2]
    nlinarith [hc.1]
  have hn := mul_nonneg hδ.le (profile_nonneg (v * (1 + c * τ')))
  refine ⟨?_, fun h => ?_⟩
  · simp only [bandDrop]
    nlinarith [mul_nonneg (sub_nonneg.2 hh) (hq'.trans hq.le), mul_nonneg hn (sub_nonneg.2 hq.le)]
  · have hpos : 0 < δ * profile (v * (1 + c * τ)) :=
      mul_pos hδ (profile_pos (by rwa [abs_mul, abs_of_pos h1]))
    simp only [bandDrop]
    nlinarith [mul_nonneg (sub_nonneg.2 hh) hq', mul_pos hpos (sub_pos.2 hq)]

/-- The drop is nowhere negative. -/
theorem bandDrop_nonneg {δ c v τ : ℝ} (hδ : 0 < δ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 4)) : 0 ≤ bandDrop δ c v τ := by
  rcases hτ.1.eq_or_lt with rfl | h
  · rw [bandDrop_zero]
  · simpa using (bandDrop_le (v := v) hδ hc le_rfl h hτ.2).1

/-- The profile is Lipschitz on the whole line. -/
theorem exists_lipschitzWith_profile : ∃ P : ℝ≥0, LipschitzWith P profile :=
  (contDiff_profile.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun u hu =>
      profile_eq_zero (not_lt.1 fun h => hu ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)) one_ne_zero

/-- The drop grows at most at a rate given by the Lipschitz constant of the profile. -/
theorem bandDrop_sub_le {δ c v τ τ' : ℝ} {P : ℝ≥0} (hP : LipschitzWith P profile)
    (hδ1 : δ ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1) (hv : |v| ≤ 2) (hτ : 0 ≤ τ) (hττ : τ ≤ τ')
    (hτ' : τ' ≤ 1 / 4) : bandDrop δ c v τ' - bandDrop δ c v τ ≤ (2 * P + 2) * (τ' - τ) := by
  have h1 : 1 ≤ 1 + c * τ := le_add_of_nonneg_right (mul_nonneg hc.1 hτ)
  have h2 : 1 ≤ 1 + c * τ' := le_add_of_nonneg_right (mul_nonneg hc.1 (hτ.trans hττ))
  set p₁ := profile (v * (1 + c * τ))
  set p₂ := profile (v * (1 + c * τ'))
  have hd := sub_nonneg.2 hττ
  have hp : p₁ - p₂ ≤ 2 * P * (τ' - τ) := by
    refine (le_abs_self _).trans ?_
    have h := hP.dist_le_mul (v * (1 + c * τ)) (v * (1 + c * τ'))
    rw [Real.dist_eq, Real.dist_eq, show v * (1 + c * τ) - v * (1 + c * τ') =
      -(v * (c * (τ' - τ))) by ring, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc.1,
      abs_of_nonneg hd] at h
    refine h.trans ?_
    have h3 : |v| * (c * (τ' - τ)) ≤ 2 * (τ' - τ) :=
      mul_le_mul hv (mul_le_of_le_one_left hd hc.2) (mul_nonneg hc.1 hd) two_pos.le
    calc (P : ℝ) * (|v| * (c * (τ' - τ))) ≤ P * (2 * (τ' - τ)) :=
          mul_le_mul_of_nonneg_left h3 P.2
      _ = 2 * P * (τ' - τ) := by ring
  have he : (1 - 2 * τ / (1 + c * τ)) - (1 - 2 * τ' / (1 + c * τ')) =
      2 * (τ' - τ) / ((1 + c * τ) * (1 + c * τ')) := by
    rw [sub_sub_sub_cancel_left, div_sub_div _ _ (by linarith : 1 + c * τ' ≠ 0)
      (by linarith : 1 + c * τ ≠ 0)]
    congr 1 <;> ring
  have hq : (1 - 2 * τ / (1 + c * τ)) - (1 - 2 * τ' / (1 + c * τ')) ≤ 2 * (τ' - τ) := by
    rw [he]
    exact div_le_self (by linarith) (one_le_mul_of_one_le_of_one_le h1 h2)
  have hq1 : 1 - 2 * τ / (1 + c * τ) ≤ 1 := sub_le_self _ (div_nonneg (by linarith) (by linarith))
  have hq1' : 0 ≤ 1 - 2 * τ / (1 + c * τ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hq2 : 0 ≤ (1 - 2 * τ / (1 + c * τ)) - (1 - 2 * τ' / (1 + c * τ')) := by
    rw [he]
    positivity
  rw [show bandDrop δ c v τ' - bandDrop δ c v τ = δ * ((p₁ - p₂) * (1 - 2 * τ / (1 + c * τ)) +
    p₂ * ((1 - 2 * τ / (1 + c * τ)) - (1 - 2 * τ' / (1 + c * τ')))) by
      simp only [bandDrop, p₁, p₂]; ring]
  have hp0 : 0 ≤ p₁ - p₂ := sub_nonneg.2 (profile_le_of_abs_le (by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + c * τ),
      abs_of_pos (by linarith : 0 < 1 + c * τ')]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hc.1]) (abs_nonneg v)))
  refine (mul_le_of_le_one_left (add_nonneg (mul_nonneg hp0 hq1')
    (mul_nonneg (profile_nonneg _) hq2)) hδ1).trans ?_
  nlinarith [mul_le_of_le_one_right hp0 hq1,
    mul_le_of_le_one_left hq2 (profile_le_one (v * (1 + c * τ')))]

/-- Along the slanted frame with a small enough negative value the level grows strictly with the
share. -/
theorem level_lt {δ v τ τ' : ℝ} {P : ℝ≥0} (hP : LipschitzWith P profile) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hv : |v| ≤ 5 / 4) (hτ : 0 ≤ τ) (hττ : τ < τ') (hτ' : τ' ≤ 1 / 4) :
    frameA δ (1 / (8 * (P + 1))) v * bandDrop δ (1 - slant v) v τ + 2 * v ^ 2 * τ <
      frameA δ (1 / (8 * (P + 1))) v * bandDrop δ (1 - slant v) v τ' + 2 * v ^ 2 * τ' := by
  rcases le_or_gt |v| (1 / 2) with h | h
  · rw [frameA_eq h, slant_eq_one h]
    simp only [bandDrop, sub_self, zero_mul, add_zero, mul_one, div_one]
    have hp : 0 < δ * profile v := mul_pos hδ (profile_pos (by linarith))
    nlinarith [mul_pos (mul_pos hp hp) (sub_pos.2 hττ),
      mul_nonneg (sq_nonneg v) (sub_pos.2 hττ).le]
  · have hc : 1 - slant v ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := ramp_mem (3 - 4 * |v|)
      exact ⟨sub_nonneg.2 h1, sub_le_self _ h0⟩
    have hc0 : 0 < 1 / (8 * ((P : ℝ) + 1)) := by positivity
    have h1 := (bandDrop_le (v := v) hδ hc hτ hττ hτ').1
    have h2 := bandDrop_sub_le hP hδ1 hc (show |v| ≤ 2 by linarith) hτ hττ.le hτ'
    have ha := neg_le_frameA (v := v) hδ.le hc0.le hv
    have h3 : 1 / (8 * ((P : ℝ) + 1)) * ((2 * P + 2) * (τ' - τ)) = (τ' - τ) / 4 := by
      field_simp
      ring
    have h4 : 1 / 2 < 2 * v ^ 2 := by nlinarith [sq_abs v]
    have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
    nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.2 h1),
      mul_lt_mul_of_pos_right h4 (sub_pos.2 hττ)]

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D) {δ : ℝ} (x : D.crossings)

/-- A point at a share from the overcrossing arc is in the band. -/
theorem band_over_mem {u τ : ℝ} (hτ : 0 ≤ τ) (h : |u| * (1 + τ) ≤ 1) :
    lift (X.box x (u, -(τ * u))) (δ * profile u - bandDrop δ 1 u τ) ∈
      band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  refine ⟨u * (1 + τ), abs_le.1 (by rwa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + τ)]),
    τ / (1 + τ), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩, lift_inj.2 ⟨?_, ?_⟩⟩
  · congr 1
    ext <;> simp only <;> field_simp
    ring
  · simp only [bandDrop, profile_neg, one_mul]
    ring

/-- A point at a share from the undercrossing arc in a slanted section is in the band. -/
theorem band_under_mem {v χ τ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : |v| * (1 + (1 - χ) * τ) ≤ 1) :
    lift (X.box x (-(τ * v), v - χ * (τ * v)))
        (-(δ * profile v) + bandDrop δ (1 - χ) v τ) ∈
      band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  have hc : 0 < 1 + (1 - χ) * τ := by nlinarith [hχ.2, hτ.1]
  refine ⟨-(v * (1 + (1 - χ) * τ)), abs_le.1 (by rwa [abs_neg, abs_mul, abs_of_pos hc]),
    (1 - χ * τ) / (1 + (1 - χ) * τ),
    ⟨div_nonneg (by nlinarith [hχ.1, hχ.2, hτ.1, hτ.2]) hc.le,
      (div_le_one hc).2 (by nlinarith [hτ.1])⟩, lift_inj.2 ⟨?_, ?_⟩⟩
  · have he : (1 - χ * τ) / (1 + (1 - χ) * τ) * -(v * (1 + (1 - χ) * τ)) =
        -(v * (1 - χ * τ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hc.ne']
      ring
    congr 1
    ext <;> simp only
    · linear_combination he
    · linear_combination he
  · have he : (1 - χ * τ) / (1 + (1 - χ) * τ) = 1 - τ / (1 + (1 - χ) * τ) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
      ring
    simp only [bandDrop, profile_neg, he]
    ring

/-- A point of a band in the wide square is one of its points. -/
theorem exists_of_mem_band {p : ℝ × ℝ} (hp : p ∈ wide) {z : ℝ}
    (h : lift (X.box x p) z ∈
      band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s))) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ e ∈ Icc (0 : ℝ) 1,
      p = ((1 - e) * s, -(e * s)) ∧ z = (1 - 2 * e) * (δ * profile s) := by
  obtain ⟨s, hs, e, he, heq⟩ := h
  obtain ⟨h1, h2⟩ := lift_inj.1 heq
  refine ⟨s, hs, e, he, X.injOn_box x hp ?_ h1, by simp only [h2, profile_neg]; ring⟩
  exact ⟨⟨by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩,
    by nlinarith [hs.1, hs.2, he.1, he.2], by nlinarith [hs.1, hs.2, he.1, he.2]⟩

/-- Near the overcrossing arc the points of the band have small shares. -/
theorem eventually_band_over (hδ : 0 < δ) {u₀ : ℝ} (h₀ : |u₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      lift (X.box x (p.1, p.2.1)) p.2.2 ∈
          band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) →
        ∃ τ ∈ Icc (0 : ℝ) (1 / 4), |p.1| * (1 + τ) ≤ 1 ∧ p.2.1 = -(τ * p.1) ∧
          p.2.2 = δ * profile p.1 - bandDrop δ 1 p.1 τ := by
  have h0 : 0 < δ * profile 0 := mul_pos hδ (profile_pos (by simp))
  obtain ⟨a1, a2⟩ := abs_le.1 h₀
  have hev : ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      (p.1, p.2.1) ∈ wide ∧
        (8 * |p.2.1| < |p.1| ∨ 3 / 4 * (δ * profile 0) < p.2.2) := by
    refine ((show Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) by fun_prop).continuousAt.eventually
      (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((u₀, 0) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
          ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).and ?_
    rcases eq_or_ne u₀ 0 with rfl | hne
    · exact ((continuous_snd.snd.continuousAt (x := ((0 : ℝ), (0 : ℝ), δ * profile 0)))
        |>.eventually_const_lt (show 3 / 4 * (δ * profile 0) < δ * profile 0 by linarith)).mono
          fun p hp => Or.inr hp
    · exact ((show Continuous fun p : ℝ × ℝ × ℝ => 8 * |p.2.1| by fun_prop).continuousAt
        |>.eventually_lt (show Continuous fun p : ℝ × ℝ × ℝ => |p.1| by fun_prop).continuousAt
          (by simpa using hne)).mono fun p hp => Or.inl hp
  filter_upwards [hev] with ⟨u, v, z⟩ ⟨hw, hcase⟩ hmem
  obtain ⟨s, hs, e, he, hp, hz⟩ := X.exists_of_mem_band x hw hmem
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
  simp only at hz hcase ⊢
  have he8 : e < 1 / 8 := by
    rcases hcase with h | h
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg he.1, abs_of_nonneg (sub_nonneg.2 he.2)] at h
      nlinarith [abs_nonneg s]
    · have h2 : δ * profile s ≤ δ * profile 0 :=
        mul_le_mul_of_nonneg_left (profile_le_of_abs_le (by simp)) hδ.le
      rw [hz] at h
      nlinarith [mul_nonneg hδ.le (profile_nonneg s)]
  have he1 : 1 - e ≠ 0 := by linarith
  have hpos : 0 < 1 - e := by linarith
  refine ⟨e / (1 - e), ⟨div_nonneg he.1 hpos.le, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith
  · rw [abs_mul, abs_of_pos hpos, show (1 - e) * |s| * (1 + e / (1 - e)) = |s| by
      field_simp; ring]
    exact abs_le.2 hs
  · field_simp
  · rw [hz, bandDrop, one_mul, show (1 - e) * s * (1 + e / (1 - e)) = s by field_simp; ring]
    field_simp
    ring

/-- Near the undercrossing arc the points of the band have small shares in slanted sections. -/
theorem eventually_band_under (hδ : 0 < δ) {v₀ : ℝ} (h₀ : |v₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((v₀, 0, 0) : ℝ × ℝ × ℝ),
      lift (X.box x (p.2.1, p.1 + slant p.1 * p.2.1)) (-(δ * profile p.1) + p.2.2) ∈
          band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) →
        ∃ τ ∈ Icc (0 : ℝ) (1 / 4), |p.1| * (1 + (1 - slant p.1) * τ) ≤ 1 ∧
          p.2.1 = -(τ * p.1) ∧ p.2.2 = bandDrop δ (1 - slant p.1) p.1 τ := by
  have h0 : 0 < δ * profile 0 := mul_pos hδ (profile_pos (by simp))
  have hsc : Continuous slant := by unfold slant ramp; fun_prop
  have hpc := contDiff_profile.continuous
  obtain ⟨a1, a2⟩ := abs_le.1 h₀
  have hev : ∀ᶠ p in 𝓝 ((v₀, 0, 0) : ℝ × ℝ × ℝ),
      (p.2.1, p.1 + slant p.1 * p.2.1) ∈ wide ∧
        (8 * |p.2.1| < |p.1| ∨ -(δ * profile p.1) + p.2.2 < -(3 / 4) * (δ * profile 0)) := by
    refine ((show Continuous fun p : ℝ × ℝ × ℝ => (p.2.1, p.1 + slant p.1 * p.2.1) by
      fun_prop).continuousAt.eventually
      (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((0 : ℝ), v₀ + slant v₀ * 0) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
          ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).and ?_
    rcases eq_or_ne v₀ 0 with rfl | hne
    · exact ((show Continuous fun p : ℝ × ℝ × ℝ => -(δ * profile p.1) + p.2.2 by
        fun_prop).continuousAt.eventually_lt_const (by simp only; linarith)).mono
          fun p hp => Or.inr hp
    · exact ((show Continuous fun p : ℝ × ℝ × ℝ => 8 * |p.2.1| by fun_prop).continuousAt
        |>.eventually_lt (show Continuous fun p : ℝ × ℝ × ℝ => |p.1| by fun_prop).continuousAt
          (by simpa using hne)).mono fun p hp => Or.inl hp
  filter_upwards [hev] with ⟨v, u, η⟩ ⟨hw, hcase⟩ hmem
  obtain ⟨s, hs, e, he, hp, hz⟩ := X.exists_of_mem_band x hw hmem
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
  simp only at h1 h2 hz hcase ⊢
  subst h1
  obtain ⟨χ0, χ1⟩ := ramp_mem (3 - 4 * |v|)
  change 0 ≤ slant v at χ0
  change slant v ≤ 1 at χ1
  generalize hχ : slant v = χ at *
  obtain rfl : v = -(s * (e + χ * (1 - e))) := by linarith
  have hd : 0 ≤ e + χ * (1 - e) := by nlinarith [he.1, he.2]
  have hd1 : e + χ * (1 - e) ≤ 1 := by nlinarith [he.2]
  have he8 : 7 / 8 < e := by
    rcases hcase with h | h
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (sub_nonneg.2 he.2)] at h
      nlinarith [abs_nonneg s, mul_le_of_le_one_right (abs_nonneg s) hd1]
    · have h2 : δ * profile s ≤ δ * profile 0 :=
        mul_le_mul_of_nonneg_left (profile_le_of_abs_le (by simp)) hδ.le
      rw [hz] at h
      nlinarith [mul_nonneg hδ.le (profile_nonneg s)]
  have hpos : 0 < e + χ * (1 - e) := by nlinarith [he.2]
  have hinv : 1 + (1 - χ) * ((1 - e) / (e + χ * (1 - e))) = (e + χ * (1 - e))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
    ring
  have hv : -(s * (e + χ * (1 - e))) * (1 + (1 - χ) * ((1 - e) / (e + χ * (1 - e)))) = -s := by
    rw [hinv, neg_mul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  refine ⟨(1 - e) / (e + χ * (1 - e)), ⟨div_nonneg (sub_nonneg.2 he.2) hpos.le, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    nlinarith [he.2]
  · have hnn : 0 ≤ 1 + (1 - χ) * ((1 - e) / (e + χ * (1 - e))) :=
      add_nonneg zero_le_one (mul_nonneg (sub_nonneg.2 χ1)
        (div_nonneg (sub_nonneg.2 he.2) hpos.le))
    rw [← abs_of_nonneg hnn, ← abs_mul, hv, abs_neg]
    exact abs_le.2 hs
  · rw [mul_neg, neg_neg, mul_comm s, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  · rw [bandDrop, hv, profile_neg s]
    have hq : 1 - 2 * ((1 - e) / (e + χ * (1 - e))) /
        (1 + (1 - χ) * ((1 - e) / (e + χ * (1 - e)))) = 2 * e - 1 := by
      rw [hinv, div_inv_eq_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
      ring
    rw [hq]
    linarith

end BoxSystem

end SkeinStructure.StateSurface

end
