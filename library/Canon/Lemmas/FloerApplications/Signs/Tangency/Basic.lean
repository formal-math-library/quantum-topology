/-
Short steps of an isotopy in which at most one tangency with the fixed curves is passed.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision

/-!
# Elementary steps

In a short step the new circles are the graphs of `r sin` over the old ones in common bands.  The
graphs of the multiples `t r sin`, `0 ≤ t ≤ 1`, join them.  The step is elementary when these
graphs touch the fixed curves at one point at most, and the height `t` restricted to the fixed
curve has a non-degenerate critical point there.  Without such a point the step is a small
translate of the crossings; with one, two crossings are born or die.

## Main results

* `FarFloer.Signs.levelThrough`: the multiple through a point of a band.
* `FarFloer.Signs.IsElementaryStep`: the elementary steps, which are short steps.
-/

noncomputable section

open Set Function FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- The `t` for which the graph of `t r sin` in the band `G` passes through `x`. -/
def levelThrough (G : ℝ × ℝ → S) (r : ℝ) (x : S) : ℝ :=
  (invFunOn G {q | |q.2| < 1} x).2 / (r * Real.sin (invFunOn G {q | |q.2| < 1} x).1)

/-- The level through a point is the quotient of the height by the wave. -/
theorem levelThrough_apply {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} {q : ℝ × ℝ}
    (hq : |q.2| < 1) : levelThrough G r (G q) = q.2 / (r * Real.sin q.1) := by
  have hex : ∃ p ∈ {p : ℝ × ℝ | |p.2| < 1}, G p = G q := ⟨q, hq, rfl⟩
  obtain ⟨h₂, k, hk⟩ := hG.injective _ q (invFunOn_mem hex) hq (invFunOn_eq hex)
  rw [levelThrough, h₂, show (invFunOn G {q | |q.2| < 1} (G q)).1 = q.1 + k * (2 * π) by
    linarith, Real.sin_add_int_mul_two_pi]

/-- The circles `β'` are an elementary step from `β`: a short step in whose bands the graphs of
`t r sin`, `t ∈ [0, 1]`, have one point of tangency with the curves `α` at most, where the second
derivative of the level along the curve is not zero. -/
structure IsElementaryStep (K : Set S) (r : ℝ) (α : m → ℝ → S) (β β' : n → ℝ → S) : Prop where
  /-- The old circles. -/
  system_left : IsCircleSystem K β
  /-- The new circles. -/
  system_right : IsCircleSystem K β'
  /-- The old circles are transverse to the fixed curves. -/
  transverse_left : IsTransverse α β
  /-- The new circles are transverse to the fixed curves. -/
  transverse_right : IsTransverse α β'
  /-- The common bands with one tangency at most. -/
  exists_bands : ∃ G : n → ℝ × ℝ → S, IsBandFamily K G ∧
    (∀ i, range (β i) = range fun θ => G i (θ, 0)) ∧
    (∀ i, range (β' i) = range fun θ => G i (θ, r * Real.sin θ)) ∧
    (∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0)) ∧
    {x : S | ∃ i j σ θ, ∃ t ∈ Icc (0 : ℝ) 1, α j σ = x ∧ x = G i (θ, t * (r * Real.sin θ)) ∧
      signedArea (curveVelocity (α j) σ)
        (curveVelocity (fun u => G i (u, t * (r * Real.sin u))) θ) = 0}.Subsingleton ∧
    ∀ i j σ θ, ∀ t ∈ Icc (0 : ℝ) 1, α j σ = G i (θ, t * (r * Real.sin θ)) →
      signedArea (curveVelocity (α j) σ)
        (curveVelocity (fun u => G i (u, t * (r * Real.sin u))) θ) = 0 →
      deriv (deriv fun s => levelThrough (G i) r (α j s)) σ ≠ 0

end FarFloer.Signs

end
