import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Filter Set Topology MeasureTheory

section PiecewiseContinuous

variable {E : Type*} [TopologicalSpace E]

/-- A function `f : ℝ → E` is *piecewise continuous on `[a, b]`* if there are real numbers
`a = x₀ ≤ x₁ ≤ ⋯ ≤ xₖ = b` and functions `g₁, …, gₖ` such that each `gᵢ` is continuous on the
closed interval `[xᵢ₋₁, xᵢ]` and agrees with `f` on the open interval `(xᵢ₋₁, xᵢ)`. Here the
partition is `x : Fin (k + 1) → ℝ` and the pieces are `g : Fin k → ℝ → E`, with piece `i` living
on `[x i.castSucc, x i.succ]`. The values of `f` at the partition points are unconstrained. No
function is piecewise continuous on `[a, b]` when `b < a`, and every function is piecewise
continuous on `[a, a]`. Piecewise continuity on `[a, ∞)` is
`∀ b, a ≤ b → PiecewiseContinuousOn f a b`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Appendix A4, unnumbered
(piecewise continuous function), p. 563.
Catalogue: nt-def-piecewise-continuous-function. -/
def PiecewiseContinuousOn (f : ℝ → E) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (x : Fin (k + 1) → ℝ) (g : Fin k → ℝ → E),
    x 0 = a ∧ x (Fin.last k) = b ∧ Monotone x ∧
      ∀ i : Fin k, ContinuousOn (g i) (Icc (x i.castSucc) (x i.succ)) ∧
        EqOn f (g i) (Ioo (x i.castSucc) (x i.succ))

end PiecewiseContinuous

section Improper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *improper integral* `∫_a^∞ f(t) dt` of `f : ℝ → E` converges to `I`: `f` is interval
integrable on every `[a, b]` with `a ≤ b`, and `∫ t in a..b, f t` tends to `I` as `b → ∞`. This
is the improper (possibly conditionally convergent) integral, not the Lebesgue integral over
`(a, ∞)`. The source assumes `f` piecewise continuous on `[a, ∞)`, which implies the integrability
hypothesis.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Appendix A4, unnumbered
(improper integral), p. 563.
Catalogue: nt-def-improper-integral. -/
def HasImproperIntegral (f : ℝ → E) (a : ℝ) (I : E) : Prop :=
  (∀ b, a ≤ b → IntervalIntegrable f volume a b) ∧
    Tendsto (fun b => ∫ t in a..b, f t) atTop (𝓝 I)

open Classical in
/-- The value `∫_a^∞ f(t) dt` of the improper integral of `f : ℝ → E` over `[a, ∞)`: the limit
of `∫ t in a..b, f t` as `b → ∞` when `HasImproperIntegral f a I` holds for some `I` (that limit
is unique), and `0` when the improper integral diverges. Returning `0` follows Mathlib's
convention for integrals that do not exist.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Appendix A4, unnumbered
(improper integral), p. 563.
Catalogue: nt-def-improper-integral. -/
def improperIntegral (f : ℝ → E) (a : ℝ) : E :=
  if h : ∃ I, HasImproperIntegral f a I then h.choose else 0

end Improper
