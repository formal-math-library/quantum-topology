/-
The region of the plane covered by two standard discs and the band between them.
-/
import Canon.Lemmas.Clasper.StackedTrees
import Mathlib.Analysis.Convex.PathConnected

/-!
# The region of an edge

Two standard discs joined by the standard band cover a region of the plane which is star-shaped
about the midpoint of the band.

## Main results

* `ComplementaryLemmas.Clasper.edgeRegion`: the region of the plane.
* `ComplementaryLemmas.Clasper.isPreconnected_interior_edgeRegion`: its interior is connected.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Topology

/-- The region of the plane covered by the standard disc, the standard band and the second disc at
the other end of the band. -/
def edgeRegion : Set ℂ := {ζ | ((0 : ℝ), ζ) ∈ stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand}

/-- If a set is star-shaped about an interior point, then so is its interior. -/
theorem starConvex_interior {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s : Set E} {x : E} (h : StarConvex ℝ x s)
    (hx : x ∈ interior s) : StarConvex ℝ x (interior s) := by
  intro y hy a b ha hb hab
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    rwa [hab, one_smul, zero_smul, add_zero]
  · have ho : IsOpen ((fun z => a • x + b • z) '' interior s) :=
      ((isOpenMap_add_left (a • x)).comp (isOpenMap_smul₀ hb.ne')) _ isOpen_interior
    refine interior_maximal ?_ ho (mem_image_of_mem _ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact h (interior_subset hz) ha hb.le hab

/-- The region of an edge is symmetric about the midpoint of the band. -/
theorem sub_mem_edgeRegion {ζ : ℂ} (h : ζ ∈ edgeRegion) : 26 / 5 - ζ ∈ edgeRegion := by
  rcases h with (h | ⟨q, hq, hqζ⟩) | h
  · exact Or.inl (Or.inr ⟨_, h, by rw [stdFlip_false]⟩)
  · rw [stdFlip_false] at hqζ
    have h1 : q.1 = 0 := congrArg Prod.fst hqζ
    have h2 : 26 / 5 - q.2 = ζ := congrArg Prod.snd hqζ
    refine Or.inl (Or.inl ?_)
    have e : ((0 : ℝ), 26 / 5 - ζ) = q := Prod.ext h1.symm (by rw [← h2]; ring)
    rwa [e]
  · obtain ⟨-, ha, hb, hc⟩ := h
    refine Or.inr ⟨rfl, ?_, ?_, ?_⟩
    · show (2 : ℝ) ≤ (26 / 5 - ζ).re
      norm_num [Complex.sub_re]
      change ζ.re ≤ 16 / 5 at hb
      linarith
    · show (26 / 5 - ζ).re ≤ 16 / 5
      norm_num [Complex.sub_re]
      change 2 ≤ ζ.re at ha
      linarith
    · show |(26 / 5 - ζ).im| ≤ 21 / 10
      norm_num [Complex.sub_im]
      exact hc

/-- The region of an edge is star-shaped about the midpoint of the band. -/
theorem starConvex_edgeRegion : StarConvex ℝ (13 / 5 : ℂ) edgeRegion := by
  have hdisc : ∀ ζ : ℂ, ((0 : ℝ), ζ) ∈ stdDisc → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • (13 / 5 : ℂ) + b • ζ ∈ edgeRegion := by
    rintro ζ ⟨-, hn, hk⟩ a b ha hb hab
    have hn' : ‖a • (13 / 5 : ℂ) + b • ζ‖ ≤ 29 / 10 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h1 : ‖(13 / 5 : ℂ)‖ = 13 / 5 := by norm_num
      rw [h1]
      have h2 : b * ‖ζ‖ ≤ b * (29 / 10) := mul_le_mul_of_nonneg_left hn hb
      nlinarith
    have e0 := hk 0
    have e1 := hk 1
    have e2 := hk 2
    simp only [slotDir_one_eq, slotDir_two_eq, slotDir_zero, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, map_one, Complex.one_re, Complex.one_im] at e0 e1 e2
    have hre : (a • (13 / 5 : ℂ) + b • ζ).re = a * (13 / 5) + b * ζ.re := by
      simp
    have him : (a • (13 / 5 : ℂ) + b • ζ).im = b * ζ.im := by
      simp
    rcases le_total (a • (13 / 5 : ℂ) + b • ζ).re 2 with hle | hge
    · refine Or.inl (Or.inl ⟨rfl, hn', fun k => ?_⟩)
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · simpa [slotDir_zero] using hle
      · simp only [slotDir_one_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        rw [hre, him]
        nlinarith
      · simp only [slotDir_two_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        rw [hre, him]
        nlinarith
    · refine Or.inr ⟨rfl, hge, ?_, ?_⟩
      · show (a • (13 / 5 : ℂ) + b • ζ).re ≤ 16 / 5
        rw [hre]
        nlinarith
      · show |(a • (13 / 5 : ℂ) + b • ζ).im| ≤ 21 / 10
        have h1 : (a • (13 / 5 : ℂ) + b • ζ).re ^ 2 + (a • (13 / 5 : ℂ) + b • ζ).im ^ 2 ≤
            (29 / 10) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn' 2
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
          nlinarith
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        nlinarith
  intro ζ hζ a b ha hb hab
  rcases hζ with (h | ⟨q, hq, hqζ⟩) | h
  · exact hdisc ζ h a b ha hb hab
  · rw [stdFlip_false] at hqζ
    have h1 : q.1 = 0 := congrArg Prod.fst hqζ
    have h2 : 26 / 5 - q.2 = ζ := congrArg Prod.snd hqζ
    have e : ((0 : ℝ), q.2) = q := Prod.ext h1.symm rfl
    have h3 := sub_mem_edgeRegion (hdisc q.2 (by rwa [e]) a b ha hb hab)
    have e' : a • (13 / 5 : ℂ) + b • ζ = 26 / 5 - (a • (13 / 5 : ℂ) + b • q.2) := by
      rw [← h2]
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]
      linear_combination (26 / 5 : ℂ) * this
    rwa [e']
  · obtain ⟨-, h1, h2, h3⟩ := h
    obtain ⟨h3, h4⟩ := abs_le.1 h3
    change (2 : ℝ) ≤ ζ.re at h1
    change ζ.re ≤ 16 / 5 at h2
    change -(21 / 10) ≤ ζ.im at h3
    change ζ.im ≤ 21 / 10 at h4
    have hre : (a • (13 / 5 : ℂ) + b • ζ).re = a * (13 / 5) + b * ζ.re := by
      simp
    have him : (a • (13 / 5 : ℂ) + b • ζ).im = b * ζ.im := by
      simp
    refine Or.inr ⟨rfl, ?_, ?_, ?_⟩
    · show 2 ≤ (a • (13 / 5 : ℂ) + b • ζ).re
      rw [hre]
      nlinarith
    · show (a • (13 / 5 : ℂ) + b • ζ).re ≤ 16 / 5
      rw [hre]
      nlinarith
    · show |(a • (13 / 5 : ℂ) + b • ζ).im| ≤ 21 / 10
      rw [him]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The midpoint of the band is an interior point of the region of an edge. -/
theorem mid_mem_interior_edgeRegion : (13 / 5 : ℂ) ∈ interior edgeRegion := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (13 / 5 : ℂ) (show (0 : ℝ) < 1 / 2 by
    norm_num)) fun ζ hζ => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hζ
  have h1 := (Complex.abs_re_le_norm (ζ - 13 / 5)).trans hζ.le
  have h2 := (Complex.abs_im_le_norm (ζ - 13 / 5)).trans hζ.le
  have e1 : (ζ - 13 / 5).re = ζ.re - 13 / 5 := by simp
  have e2 : (ζ - 13 / 5).im = ζ.im := by simp
  rw [e1, abs_le] at h1
  rw [e2] at h2
  exact Or.inr ⟨rfl, by show (2 : ℝ) ≤ ζ.re; linarith, by show ζ.re ≤ 16 / 5; linarith,
    h2.trans (by norm_num)⟩

/-- The interior of the region of an edge is connected. -/
theorem isPreconnected_interior_edgeRegion : IsPreconnected (interior edgeRegion) :=
  ((starConvex_interior starConvex_edgeRegion mid_mem_interior_edgeRegion).isPathConnected
    mid_mem_interior_edgeRegion).isConnected.isPreconnected

end ComplementaryLemmas.Clasper
