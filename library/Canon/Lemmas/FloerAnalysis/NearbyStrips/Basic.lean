/-
Holomorphic maps of a strip near a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# Holomorphic maps near a disc

We compare a holomorphic disc with a holomorphic map of a slightly narrower strip that is near it.
On the edges the map need not take its values in the tori. The difference is measured in a chart
family along the disc, in which the tori are the real vectors.

## Main definitions

* `FloerAnalysis.NearbyStrips.IsNearbyStrip`: holomorphic maps near a given one.
* `FloerAnalysis.NearbyStrips.gap`: the difference in a chart family.
* `FloerAnalysis.NearbyStrips.edgeGap`: its imaginary part on the edges.
* `FloerAnalysis.NearbyStrips.IsApproaching`: sequences that tend to the disc.
-/

open FloerAnalysis.TR Filter HeegaardFloer MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

variable (d) in
/-- The map `U` is holomorphic on the strip `μ ≤ re ζ ≤ 1 - μ`, and its values are near those of `q`
in the sense of the neighbourhood `O` of the diagonal. -/
structure IsNearbyStrip [ChartedSpace (Fin d → ℂ) X] (q : ℂ → X) (O : Set (X × X)) (μ : ℝ)
    (U : ℂ → X) : Prop where
  contMDiffAt (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω U ζ
  mem (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : (q ζ, U ζ) ∈ O

/-- The difference of a map `U` and the section `ξ` of a chart family with the coordinates `Ψ`. -/
def gap (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (ξ : ℝ × ℝ → Fin d → ℂ) (U : ℂ → X) (ζ : ℂ) : Fin d → ℂ :=
  Ψ ((ζ.re, ζ.im), U ζ) - ξ (ζ.re, ζ.im)

/-- The size of the imaginary part of the difference at the two edges of the strip
`μ ≤ re ζ ≤ 1 - μ`, at the time `t`. -/
def edgeGap (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (ξ : ℝ × ℝ → Fin d → ℂ) (U : ℂ → X) (μ t : ℝ) : ℝ :=
  ‖TorusChart.coordIm d (gap Ψ ξ U ⟨μ, t⟩)‖ ^ 2 + ‖TorusChart.coordIm d (gap Ψ ξ U ⟨1 - μ, t⟩)‖ ^ 2

/-- The maps `U n` of the strips `μ n ≤ re ζ ≤ 1 - μ n` tend to `q`. Their differences, divided by
`N n`, are bounded by `C` in the mean square, also on the lines at the distance at most `ℓ` from an
edge, and the imaginary parts on the edges tend to zero. -/
structure IsApproaching [ChartedSpace (Fin d → ℂ) X] (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (q : ℂ → X) (C ℓ : ℝ) (μ N : ℕ → ℝ) (U : ℕ → ℂ → X) : Prop where
  pos : 0 < ℓ
  width_pos (n : ℕ) : 0 < μ n
  size_pos (n : ℕ) : 0 < N n
  tendsto : Tendsto μ atTop (𝓝 0)
  isNearbyStrip (O : Set (X × X)) (hO : O ∈ 𝓝ˢ (diagonal X)) :
    ∀ᶠ n in atTop, IsNearbyStrip d q O (μ n) (U n)
  integral_le (T : ℝ) : ∀ᶠ n in atTop,
    ∫ ζ in Icc (μ n) (1 - μ n) ×ℂ Icc (-T) T, ‖gap Ψ ξ (U n) ζ‖ ^ 2 ≤ C * N n ^ 2
  integral_line_le (T : ℝ) : ∀ᶠ n in atTop, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ r ∈ Icc (μ n) ℓ,
    ∫ t in (-T)..T, ‖gap Ψ ξ (U n) ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2 ≤ C * N n ^ 2
  tendsto_edge (T : ℝ) : Tendsto (fun n => (∫ t in (-T)..T, edgeGap Ψ ξ (U n) (μ n) t) / N n ^ 2)
    atTop (𝓝 0)

end FloerAnalysis.NearbyStrips
