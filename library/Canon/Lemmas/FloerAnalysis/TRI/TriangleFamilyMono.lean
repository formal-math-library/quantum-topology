/-
A family over the triangle of one corner size is one of every larger corner size.
-/
import Canon.FloerAnalysis.Triangle

/-!
# The corner size

The ends of the triangle shrink when the corner size grows, so a family over the triangle that
is its three paths beyond one size is so beyond every larger size.

## Main results

* `FloerAnalysis.incomingEnd_antitone`, `FloerAnalysis.outgoingEnd_antitone`: the ends shrink.
* `FloerAnalysis.IsTriangleFamily.mono`: the larger sizes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The incoming end shrinks when the corner size grows. -/
theorem incomingEnd_antitone : Antitone incomingEnd := fun _ _ hT _ hz =>
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT Real.pi_pos.le))
    (norm_nonneg _)).trans_lt hz

/-- The outgoing end shrinks when the corner size grows. -/
theorem outgoingEnd_antitone : Antitone outgoingEnd := fun _ _ hT _ hz =>
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT Real.pi_pos.le))
    (norm_nonneg _)).trans_lt hz

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A family of one corner size is one of every larger corner size. -/
theorem IsTriangleFamily.mono {T T' : ℝ} (h : IsTriangleFamily a b c B V g Jab Jbc Jac T J)
    (hT : T ≤ T') : IsTriangleFamily a b c B V g Jab Jbc Jac T' J :=
  ⟨h.1, h.2.1, fun z hz he => h.2.2.1 z hz (incomingEnd_antitone hT he),
    fun z hz he => h.2.2.2.1 z hz (incomingEnd_antitone hT he),
    fun z hz he => h.2.2.2.2 z hz (outgoingEnd_antitone hT he)⟩

end FloerAnalysis
