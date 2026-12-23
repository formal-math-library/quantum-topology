/-
Arcs leaving a square when it is shrunk to its centre.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Arcs at a shrunk square

The square around the origin of the plane is shrunk to the origin by a map which multiplies each
point by a factor that depends on its norm and increases beyond the square.  Two graphs over the
height, which leave the square through its top and its bottom, then become one arc through the
origin, which still meets each horizontal line at most once.

## Main results

* `DefectTQFT.FRS.exists_shrunkArc`: the arc.
-/

open Set Filter Topology

namespace DefectTQFT.FRS

variable {w f g : ℝ → ℝ} {R ε : ℝ}

/-- A point above the top or below the bottom of the square has its height as norm. -/
theorem norm_eq_of_abs_le {x y : ℝ} (hx : |x| ≤ 1) (hy : 1 ≤ |y|) : ‖((x, y) : ℝ × ℝ)‖ = |y| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right (hx.trans hy)]

/-- **The arc at a shrunk square.** -/
theorem exists_shrunkArc (hR : 1 < R) (hw : ContinuousOn w (Icc 1 R)) (hw1 : w 1 = 1)
    (hwa : StrictAntiOn w (Icc 1 R)) (hf : Continuous f) (hg : Continuous g) (hf1 : |f 1| < 1)
    (hg1 : |g (-1)| < 1) (hε : 0 < ε) :
    ∃ δ ∈ Ioc 0 ε, ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc (-δ) δ) ∧ γ 0 = 0 ∧
      StrictMonoOn (fun t => (γ t).2) (Icc (-δ) δ) ∧ (∀ t ∈ Icc (-δ) δ, ‖γ t‖ ≤ 1) ∧
      (∀ t ∈ Icc 0 δ, ‖(f (1 + t), 1 + t)‖ ≤ R ∧
        γ t = (1 - w ‖(f (1 + t), 1 + t)‖) • (f (1 + t), 1 + t)) ∧
      ∀ t ∈ Icc (-δ) 0, ‖(g (-1 + t), -1 + t)‖ ≤ R ∧
        γ t = (1 - w ‖(g (-1 + t), -1 + t)‖) • (g (-1 + t), -1 + t) := by
  have hev : ∀ᶠ t in 𝓝[Icc 0 (R - 1)] (0 : ℝ),
      |f (1 + t)| < 1 ∧ |g (-1 - t)| < 1 ∧ (1 - w (1 + t)) * (1 + t) < 1 := by
    have h1 : Tendsto (fun t => |f (1 + t)|) (𝓝[Icc 0 (R - 1)] (0 : ℝ)) (𝓝 |f 1|) := by
      have : Continuous fun t => |f (1 + t)| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => |g (-1 - t)|) (𝓝[Icc 0 (R - 1)] (0 : ℝ)) (𝓝 |g (-1)|) := by
      have : Continuous fun t => |g (-1 - t)| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t => (1 - w (1 + t)) * (1 + t)) (𝓝[Icc 0 (R - 1)] (0 : ℝ)) (𝓝 0) := by
      have h : ContinuousOn (fun t => (1 - w (1 + t)) * (1 + t)) (Icc 0 (R - 1)) :=
        (continuousOn_const.sub (hw.comp (by fun_prop) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mul (by fun_prop)
      simpa [ContinuousWithinAt, hw1] using h 0 ⟨le_rfl, by linarith⟩
    exact (h1.eventually (gt_mem_nhds hf1)).and ((h2.eventually (gt_mem_nhds hg1)).and
      (h3.eventually (gt_mem_nhds one_pos)))
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min ε (min (η / 2) (R - 1))
  have hδ : 0 < δ := lt_min hε (lt_min (half_pos hη) (by linarith))
  have hδR : 1 + δ ≤ R := by
    linarith [(min_le_right ε (min (η / 2) (R - 1))).trans (min_le_right (η / 2) (R - 1))]
  have hδs : ∀ t ∈ Icc 0 δ, |f (1 + t)| < 1 ∧ |g (-1 - t)| < 1 ∧ (1 - w (1 + t)) * (1 + t) < 1 :=
    fun t ht => hηs ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, (min_le_right ε (min (η / 2) (R - 1))).trans (min_le_left (η / 2) (R - 1))],
      ht.1, by linarith [ht.2]⟩
  have hw0 : ∀ t ∈ Icc 0 δ, 0 ≤ 1 - w (1 + t) := fun t ht => by
    have := hwa.antitoneOn (a := 1) (b := 1 + t) ⟨le_rfl, hR.le⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
    linarith
  have hwm : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, s < t →
      (1 - w (1 + s)) * (1 + s) < (1 - w (1 + t)) * (1 + t) := fun s hs t ht hst => by
    have h1 := hwa (a := 1 + s) (b := 1 + t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
    nlinarith [hw0 s hs, hs.1]
  have hnf : ∀ t ∈ Icc 0 δ, ‖(f (1 + t), 1 + t)‖ = 1 + t := fun t ht => by
    have h : |1 + t| = 1 + t := abs_of_pos (by linarith [ht.1])
    rw [norm_eq_of_abs_le (hδs t ht).1.le (by rw [h]; linarith [ht.1]), h]
  have hng : ∀ t ∈ Icc (-δ) 0, ‖(g (-1 + t), -1 + t)‖ = 1 - t := fun t ht => by
    have h : |-1 + t| = 1 - t := by
      rw [abs_of_neg (by linarith [ht.2])]
      ring
    have h' := (hδs (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.1.le
    rw [sub_neg_eq_add] at h'
    rw [norm_eq_of_abs_le h' (by rw [h]; linarith [ht.2]), h]
  set γ : ℝ → ℝ × ℝ := fun t => if 0 ≤ t then (1 - w (1 + t)) • (f (1 + t), 1 + t) else
    (1 - w (1 - t)) • (g (-1 + t), -1 + t)
  have hγf : ∀ t ∈ Icc 0 δ, γ t = (1 - w (1 + t)) • (f (1 + t), 1 + t) := fun t ht => if_pos ht.1
  have hγg : ∀ t ∈ Icc (-δ) 0, γ t = (1 - w (1 - t)) • (g (-1 + t), -1 + t) := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · simp [γ, hw1]
    · exact if_neg (not_le.2 h)
  have hu : Icc (-δ) δ = Icc (-δ) 0 ∪ Icc 0 δ := (Icc_union_Icc_eq_Icc (by linarith) hδ.le).symm
  have hneg : ∀ t ∈ Icc (-δ) 0, -t ∈ Icc 0 δ := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨δ, ⟨hδ, min_le_left _ _⟩, γ, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (ContinuousOn.smul (continuousOn_const.sub (hw.comp (by fun_prop)
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (by fun_prop)) hγg
    · refine ContinuousOn.congr (ContinuousOn.smul (continuousOn_const.sub (hw.comp (by fun_prop)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (by fun_prop)) hγf
  · simp [γ, hw1]
  · rw [hu]
    refine StrictMonoOn.union (fun s hs t ht hst => ?_) (fun s hs t ht hst => ?_)
      ⟨right_mem_Icc.2 (by linarith), fun t ht => ht.2⟩ ⟨left_mem_Icc.2 hδ.le, fun t ht => ht.1⟩
    · have h := hwm _ (hneg t ht) _ (hneg s hs) (neg_lt_neg hst)
      simp only [hγg s hs, hγg t ht, Prod.smul_snd, smul_eq_mul]
      simp only [← sub_eq_add_neg] at h
      linarith
    · simpa only [hγf s hs, hγf t ht, Prod.smul_snd, smul_eq_mul] using hwm s hs t ht hst
  · rcases le_total 0 t with h | h
    · have ht' : t ∈ Icc 0 δ := ⟨h, ht.2⟩
      rw [hγf t ht', norm_smul, hnf t ht', Real.norm_eq_abs, abs_of_nonneg (hw0 t ht')]
      exact (hδs t ht').2.2.le
    · have ht' : t ∈ Icc (-δ) 0 := ⟨ht.1, h⟩
      have h1 := hw0 _ (hneg t ht')
      have h2 := (hδs _ (hneg t ht')).2.2.le
      rw [← sub_eq_add_neg] at h1 h2
      rw [hγg t ht', norm_smul, hng t ht', Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
  · rw [hnf t ht]
    exact ⟨by linarith [ht.2], hγf t ht⟩
  · rw [hng t ht]
    exact ⟨by linarith [ht.1], hγg t ht⟩

end DefectTQFT.FRS
