/-
Two disks of one orbit of translations differ on the strip by a shift of time.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Orbits of translations, on the strip

## Main results

* `FloerAnalysis.Orientation.exists_time_of_isTranslate`: a translate of a disk is the disk
  shifted in time on the strip.
-/

open Set Complex HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Orientation

variable {X : Type*} [TopologicalSpace X]

/-- The point of the disk with strip coordinates `(s, t)` is the image of `s + i t`. -/
theorem stripPoint_eq_stripMap (p : ℝ × ℝ) : stripPoint p = stripMap (p.1 + p.2 * I) := by
  simp only [stripPoint, stripMap]
  ring_nf

/-- A translate of a disk is, on the strip, the disk shifted in time. -/
theorem exists_time_of_isTranslate {u v : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : IsTranslate u v) : ∃ a : ℝ, ∀ p ∈ HeegaardFloer.strip,
      diskExtension v (stripPoint p) = diskExtension u (stripPoint (p.1, p.2 + a)) := by
  obtain ⟨c, hc, hv⟩ := h
  refine ⟨2 * Real.artanh (-c) / π, fun p hp => ?_⟩
  have hmem : -c ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hc
    constructor <;> linarith
  have hc' : -Real.tanh (π * (2 * Real.artanh (-c) / π) / 2) = c := by
    have he : π * (2 * Real.artanh (-c) / π) / 2 = Real.artanh (-c) := by
      field_simp
    rw [he, Real.tanh_artanh hmem, neg_neg]
  have hre : ((p.1 : ℂ) + (p.2 : ℂ) * I).re = p.1 := by simp
  have h0 : 0 ≤ ((p.1 : ℂ) + (p.2 : ℂ) * I).re := by rw [hre]; exact hp.1.1
  have h1 : ((p.1 : ℂ) + (p.2 : ℂ) * I).re ≤ 1 := by rw [hre]; exact hp.1.2
  have hz : stripMap ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_stripMap_le h0 h1)
  have hz' : diskTranslationFun c (stripMap ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∈
      Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le hc (norm_stripMap_le h0 h1))
  have he : stripPoint (p.1, p.2 + 2 * Real.artanh (-c) / π) =
      diskTranslationFun c (stripMap ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
    have := stripMap_add_mul_I (2 * Real.artanh (-c) / π) h0 h1
    rw [hc'] at this
    rw [stripPoint_eq_stripMap, ← this]
    congr 1
    push_cast
    ring
  rw [stripPoint_eq_stripMap, he, diskExtension, diskExtension, dif_pos hz, dif_pos hz']
  exact hv _ _ ((eq_diskTranslation_iff hc ⟨_, hz⟩ ⟨_, hz'⟩).1 (Subtype.ext rfl))

/-- Two translates of one disk differ on the strip by a shift of time. -/
theorem exists_time_of_isTranslate_pair {u₀ u v : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsTranslate u₀ u) (hv : IsTranslate u₀ v) : ∃ c : ℝ, ∀ p ∈ HeegaardFloer.strip,
      diskExtension v (stripPoint p) = diskExtension u (stripPoint (p.1, p.2 - c)) := by
  obtain ⟨a, ha⟩ := exists_time_of_isTranslate hu
  obtain ⟨b, hb⟩ := exists_time_of_isTranslate hv
  refine ⟨a - b, fun p hp => ?_⟩
  rw [hb p hp, ha (p.1, p.2 - (a - b)) ⟨hp.1, mem_univ _⟩]
  simp only
  congr 2
  exact Prod.ext rfl (by ring)

end FloerAnalysis.Orientation
