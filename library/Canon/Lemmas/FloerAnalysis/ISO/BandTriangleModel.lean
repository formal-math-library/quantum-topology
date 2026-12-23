/-
Two waves seen in band coordinates made positive and folded so that the second starts below zero.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Normal form of a band of waves

A change of band coordinates by signs and a half turn makes a band positive and takes the waves
`v` to the folded waves `(v.1, ± v.2)`, with the sign that makes a given wave `u` negative at the
angle zero.  The top crossing of two waves is then at the phase of their difference, and where
this difference is negative at the angle zero it changes sign just once on `[0, π]`, there.

## Main results

* `FloerAnalysis.Isotopy.exists_normalBand`: the normal form and the tops in it.
* `FloerAnalysis.Isotopy.wave_lt_iff`: the sign of the difference on `[0, π]`.
-/

open Set Function
open scoped Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- A wave after the reversal of angle and height that makes `u` negative at the angle zero. -/
def foldWave (u v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1, if u.2 < 0 then v.2 else -v.2)

/-- A multiple of the sine is its own fold. -/
theorem foldWave_sine (u : ℝ × ℝ) (r : ℝ) : foldWave u (r, 0) = (r, 0) := by
  simp [foldWave]

/-- The core is its own fold. -/
theorem foldWave_zero (u : ℝ × ℝ) : foldWave u 0 = 0 := by
  simp [foldWave, Prod.ext_iff]

/-- A wave that is not a sine is folded to one negative at zero. -/
theorem foldWave_self_neg {u : ℝ × ℝ} (hu : u.2 ≠ 0) : (foldWave u u).2 < 0 := by
  simp only [foldWave]
  split_ifs with h
  · exact h
  · exact neg_lt_zero.2 (lt_of_le_of_ne (not_lt.1 h) hu.symm)

/-- Folding keeps the size. -/
theorem abs_foldWave (u v : ℝ × ℝ) :
    |(foldWave u v).1| + |(foldWave u v).2| = |v.1| + |v.2| := by
  simp only [foldWave]
  split_ifs <;> simp

/-- A half turn changes the sign of a wave. -/
theorem wave_add_pi (v : ℝ × ℝ) (t : ℝ) : wave v (t + π) = -wave v t := by
  simp [wave]
  ring

/-- The waves agree at the phase of their difference. -/
theorem wave_waveArg (v v' : ℝ × ℝ) : wave v' (waveArg v v') = wave v (waveArg v v') :=
  sub_eq_zero.1 (by rw [wave_sub_eq_sin, sub_self, Real.sin_zero, mul_zero])

/-- At the phase of their difference the slope of the second wave is larger by the amplitude. -/
theorem slope_waveArg (v v' : ℝ × ℝ) :
    wave (-v'.2, v'.1) (waveArg v v') - wave (-v.2, v.1) (waveArg v v') = waveNorm v v' := by
  refine ((hasDerivAt_wave v' _).sub (hasDerivAt_wave v _)).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall (wave_sub_eq_sin v v'))
  exact ((((hasDerivAt_id (waveArg v v')).sub_const _).sin).const_mul _).congr_deriv (by simp)

/-- The phase of a difference that is negative at zero is within the first half turn. -/
theorem waveArg_mem_Ioo {v v' : ℝ × ℝ} (h : (v' - v).2 < 0) : waveArg v v' ∈ Ioo 0 π := by
  set c : ℂ := ⟨(v' - v).1, -(v' - v).2⟩
  have hc : 0 < c.im := neg_pos.2 h
  refine ⟨(Complex.arg_nonneg_iff.2 hc.le).lt_of_ne fun h0 => ?_,
    (Complex.arg_le_pi _).lt_of_ne fun h0 => ?_⟩
  · exact hc.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
  · exact hc.ne' (Complex.arg_eq_pi_iff.1 h0).2

/-- **The sign on the first half turn.**  A difference that is negative at zero is negative before
its phase and positive after it. -/
theorem wave_lt_iff {v v' : ℝ × ℝ} (h : (v' - v).2 < 0) {t : ℝ} (ht : t ∈ Icc 0 π) :
    (wave v' t < wave v t ↔ t < waveArg v v') ∧ (wave v t < wave v' t ↔ waveArg v v' < t) := by
  obtain ⟨h0, hπ⟩ := waveArg_mem_Ioo h
  have hN : 0 < waveNorm v v' := waveNorm_pos fun e => by simp [e] at h
  have e := wave_sub_eq_sin v v' t
  rcases lt_trichotomy t (waveArg v v') with hlt | rfl | hgt
  · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - waveArg v v') (by linarith)
      (by linarith [ht.1])
    exact ⟨iff_of_true (by nlinarith) hlt, iff_of_false (by nlinarith) hlt.not_gt⟩
  · simp [wave_waveArg]
  · have := Real.sin_pos_of_pos_of_lt_pi (x := t - waveArg v v') (by linarith) (by linarith [ht.2])
    exact ⟨iff_of_false (by nlinarith) hgt.not_gt, iff_of_true (by nlinarith) hgt⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  {G : n → ℝ × ℝ → S}

/-- **The normal form.**  A band has positive coordinates, by signs and a shift of the angle,
in which the waves are folded and the top crossings are at the phases. -/
theorem exists_normalBand {k : n} (hG : IsBand (G k)) (u : ℝ × ℝ) :
    ∃ (G' : ℝ × ℝ → S) (σ c ε : ℝ), IsBand G' ∧ IsPositiveAt G' 0 ∧ σ * σ = 1 ∧ ε * ε = 1 ∧
      (∀ p, G' p = G k (σ * p.1 + c, ε * p.2)) ∧
      (∀ v t, ε * wave (foldWave u v) t = wave v (σ * t + c)) ∧
      ∀ v v', waveArg v v' ≠ π →
        topAngle G v v' k = σ * waveArg (foldWave u v) (foldWave u v') + c := by
  obtain ⟨G₁, c, ε, h₁, hp₁, hε, hG₁, hw, hc⟩ : ∃ (G₁ : ℝ × ℝ → S) (c ε : ℝ), IsBand G₁ ∧
      IsPositiveAt G₁ 0 ∧ ε * ε = 1 ∧ (∀ p, G₁ p = G k (p.1 + c, ε * p.2)) ∧
      (∀ v t, ε * wave v t = wave v (t + c)) ∧
      ∀ v v', topAngle G v v' k = waveArg v v' + c := by
    by_cases hpos : IsPositiveAt (G k) 0
    · exact ⟨G k, 0, 1, hG, hpos, one_mul 1, by simp, by simp, by simp [topAngle, hpos]⟩
    · exact ⟨flipBand (G k), π, -1, hG.flipBand, hG.isPositive_flipBand.2 hpos, by norm_num,
        by simp [flipBand], by simp [wave_add_pi], by simp [topAngle, hpos]⟩
  by_cases hneg : u.2 < 0
  · exact ⟨G₁, 1, c, ε, h₁, hp₁, one_mul 1, hε, by simpa using hG₁,
      by simpa [foldWave, hneg] using hw, fun v v' _ => by simp [foldWave, hneg, hc]⟩
  · refine ⟨reverseBand G₁, -1, c, -ε, h₁.reverseBand, h₁.isPositive_reverseBand.2 hp₁,
      by norm_num, by rw [neg_mul_neg, hε], fun p => by simp [reverseBand, hG₁],
      fun v t => ?_, fun v v' hne => ?_⟩
    · rw [neg_one_mul, ← hw v (-t)]
      simp [foldWave, hneg, wave]
      ring
    · rw [hc, add_left_inj, neg_one_mul, waveArg, waveArg]
      set w : ℂ := ⟨(v' - v).1, -(v' - v).2⟩
      rw [show (⟨(foldWave u v' - foldWave u v).1, -(foldWave u v' - foldWave u v).2⟩ : ℂ) =
        (starRingEnd ℂ) w from Complex.ext (by simp [foldWave, w])
          (by simp [foldWave, hneg, w]; ring), Complex.arg_conj,
        if_neg (show w.arg ≠ π from hne), neg_neg]

end FloerAnalysis.Isotopy

end
