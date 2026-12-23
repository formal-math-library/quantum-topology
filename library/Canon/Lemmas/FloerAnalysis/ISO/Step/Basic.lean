/-
A wave has mean zero.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists

/-!
# A wave has mean zero

## Main results

* `FloerAnalysis.Isotopy.integral_wave`: a wave has mean zero.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- A wave has mean zero. -/
theorem integral_wave (v : ℝ × ℝ) : ∫ t in (0 : ℝ)..2 * π, wave v t = 0 := by
  unfold wave
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

end FloerAnalysis.Isotopy
