import Canon.BordismPresentation.StringNet.Decomposition
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The rim of the square

The rim runs continuously once through the points of the square on its sides, along a straight
line away from the corners, the square on its left.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet

/-- The rim is continuous. -/
theorem continuous_rim : Continuous rim := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).congr
      fun t => show ((4 * t : ℝ) : ℂ) = ⟨4 * t, 0⟩ by simp [Complex.ext_iff]
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact ((continuous_const (y := (1 : ℂ))).add ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).mul continuous_const)).congr
        fun t => show (1 : ℂ) + ((4 * t - 1 : ℝ) : ℂ) * Complex.I = ⟨1, 4 * t - 1⟩ by
          simp [Complex.ext_iff]
    · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
      · exact ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).add
          (continuous_const (y := Complex.I))).congr
          fun t => show ((3 - 4 * t : ℝ) : ℂ) + Complex.I = ⟨3 - 4 * t, 1⟩ by
            simp [Complex.ext_iff]
      · exact ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).mul
          (continuous_const (y := Complex.I))).congr
          fun t => show ((4 - 4 * t : ℝ) : ℂ) * Complex.I = ⟨0, 4 - 4 * t⟩ by
            simp [Complex.ext_iff]
      · rintro t rfl
        norm_num [Complex.ext_iff]
    · rintro t rfl
      norm_num [Complex.ext_iff]
  · rintro t rfl
    norm_num [Complex.ext_iff]

/-- The rim stays on the sides of the square. -/
theorem rim_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rim t ∈ unitSquare \ openUnitSquare := by
  rcases ht with ⟨h0, h1⟩
  simp only [rim, unitSquare, openUnitSquare, Set.mem_sdiff]
  split_ifs <;>
    · refine ⟨?_, fun h => ?_⟩
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
      · simp [Complex.mem_reProdIm] at h

/-- The times of a side of a polygon are times of the rim. -/
theorem side_time_mem {n : ℕ} (j : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((j : ℝ) + u) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  exact ⟨div_nonneg (by positivity [hu.1]) hn.le, (div_le_one hn).2 (by linarith [hu.2])⟩

/-- Every time before `1` is in one part. -/
theorem exists_part_time {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ (a : Fin q), ∃ u ∈ Ico (0 : ℝ) 1, t = ((a.1 : ℝ) + u) / q := by
  have hn' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 ≤ t * q := mul_nonneg ht.1 hn'.le
  refine ⟨⟨⌊t * q⌋₊, (Nat.floor_lt h0).2 (by nlinarith [ht.2])⟩, t * q - ⌊t * q⌋₊,
    ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (t * q)]⟩, ?_⟩
  simp [mul_div_cancel_right₀ t hn'.ne']

/-- The rim runs once round the square. -/
theorem rim_injOn : InjOn rim (Ico 0 1) := by
  rintro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ h
  simp only [rim] at h
  split_ifs at h <;> simp only [Complex.ext_iff] at h <;> linarith [h.1, h.2]

/-- Every point of the square on a side is on the rim. -/
theorem exists_rim_eq {z : ℂ} (hz : z ∈ unitSquare \ openUnitSquare) :
    ∃ t ∈ Ico (0 : ℝ) 1, rim t = z := by
  obtain ⟨⟨⟨hr0, hr1⟩, hi0, hi1⟩, hno⟩ := hz
  have h : z.im = 0 ∨ z.re = 1 ∨ z.im = 1 ∨ z.re = 0 := by
    by_contra hc
    simp only [not_or] at hc
    exact hno ⟨⟨hr0.lt_of_ne' hc.2.2.2, hr1.lt_of_ne hc.2.1⟩,
      hi0.lt_of_ne' hc.1, hi1.lt_of_ne hc.2.2.1⟩
  by_cases h1 : z.im = 0
  · exact ⟨z.re / 4, ⟨by linarith, by linarith⟩, by
      rw [rim, if_pos (by linarith)]
      apply Complex.ext <;> simp [h1]; ring⟩
  by_cases h2 : z.re = 1
  · refine ⟨(1 + z.im) / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have : 0 < z.im := hi0.lt_of_ne' h1
    rw [rim, if_neg (by linarith), if_pos (by linarith)]
    apply Complex.ext <;> simp [h2]; ring
  by_cases h3 : z.im = 1
  · refine ⟨(3 - z.re) / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have : z.re < 1 := hr1.lt_of_ne h2
    rw [rim, if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    apply Complex.ext <;> simp [h3]; ring
  · have h4 : z.re = 0 := ((h.resolve_left h1).resolve_left h2).resolve_left h3
    refine ⟨(4 - z.im) / 4, ⟨by linarith, by linarith [hi0.lt_of_ne' h1]⟩, ?_⟩
    have : z.im < 1 := hi1.lt_of_ne h3
    rw [rim, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    apply Complex.ext <;> simp [h4]; ring

end BordismPresentation.StringNets
