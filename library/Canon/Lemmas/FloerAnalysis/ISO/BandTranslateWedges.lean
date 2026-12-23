/-
The top of the cores and a wave in the oriented band.
-/
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand
import Canon.Lemmas.FloerAnalysis.ISO.BandTopTranslate

/-!
# The top in the oriented band

In the band turned to be positive the top crossing of the core and a wave `η sin (t - φ)` is the
point of the core at the angle `φ`, where the wave rises.

## Main results

* `FloerAnalysis.Isotopy.topPoint_eq_orientedBand`: the top in the oriented band.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The phase from the zero wave to a unit sine with a phase is that phase up to full turns. -/
theorem exists_waveArg_eq (φ : ℝ) :
    ∃ m : ℤ, waveArg 0 (Real.cos φ, -Real.sin φ) = φ + m * (2 * π) := by
  set c : ℂ := ⟨((Real.cos φ, -Real.sin φ) - (0 : ℝ × ℝ)).1,
    -((Real.cos φ, -Real.sin φ) - (0 : ℝ × ℝ)).2⟩ with hc
  have hre : c.re = Real.cos φ := by simp [hc]
  have him : c.im = Real.sin φ := by simp [hc]
  have hn : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, ← sq, ← sq, add_comm,
      Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have h1 := Complex.norm_mul_cos_arg c
  have h2 := Complex.norm_mul_sin_arg c
  rw [hn, one_mul] at h1 h2
  have hone : Real.cos (waveArg 0 (Real.cos φ, -Real.sin φ) - φ) = 1 := by
    rw [waveArg, ← hc, Real.cos_sub, h1, h2, hre, him, ← sq, ← sq, add_comm,
      Real.sin_sq_add_cos_sq]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hone
  exact ⟨m, by linarith⟩

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The top of the cores and a wave is the zero at which the wave rises in the oriented band. -/
theorem topPoint_eq_orientedBand {k : Fin D.d} (hG : IsBand (G k)) {η : ℝ} (hη : 0 < η) (φ : ℝ) :
    topPoint G 0 (η * Real.cos φ, -(η * Real.sin φ)) k = HS.orientedBand (G k) (φ, 0) := by
  obtain ⟨α, e, hcase, hval⟩ := HS.exists_orientedBand_eq (G k)
  obtain ⟨m, hm⟩ := exists_waveArg_eq φ
  have ht : topAngle G 0 (η * Real.cos φ, -(η * Real.sin φ)) k = φ + α + m * (2 * π) := by
    rw [topAngle_scale hη, topAngle, hm]
    rcases hcase with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩
    · rw [if_pos hp]; ring
    · rw [if_neg hp]; ring
  rw [hval, topPoint, ht]
  simp only [mul_zero, show wave (0 : ℝ × ℝ) (φ + α + m * (2 * π)) = 0 by simp [wave]]
  exact hG.periodic_int m _ _

end FloerAnalysis.Isotopy
