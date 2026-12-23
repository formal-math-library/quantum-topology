/-
Graphs of multiples of the sine in bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Chain
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Graphs of multiples of the sine

## Main results

* `FarFloer.Signs.bandGraph_sin`: the graphs of a multiple of the sine are graphs of waves.
* `FarFloer.Signs.waveGraph_zero`: the cores are the graphs of the zero wave.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.Isotopy

namespace FarFloer.Signs

variable {S : Type*} {n : Type*} (G : n → ℝ × ℝ → S)

/-- The graphs of a multiple of the sine. -/
theorem bandGraph_sin (a c : ℝ) :
    bandGraph G (fun _ u => a * Real.sin u) c = waveGraph G (c * a, 0) :=
  funext₂ fun i u => by simp [bandGraph, waveGraph, wave, mul_assoc]

/-- The cores as graphs of the zero wave. -/
theorem waveGraph_zero : waveGraph G 0 = fun i u => G i (u, 0) :=
  funext₂ fun i u => by simp [waveGraph, wave]

end FarFloer.Signs
