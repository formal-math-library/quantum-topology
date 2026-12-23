/-
Borel transform, Borel summation and resurgence of formal power series.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.UnitInterval

/-!
# Borel summation of formal power series

A formal power series `∑ aₙ τⁿ` with complex coefficients has the Borel transform
`∑ aₙ ζⁿ / n!`.  When the transform converges near `0` its germ there may be continued
analytically, and a Borel sum is a Laplace transform of such a continuation along a ray.

* `PowerSeries.borelTransform`: the Borel transform.
* `PowerSeries.IsGevreyOne`: the bound `|aₙ| ≤ C^(n+1) n!`.
* `PowerSeries.HasBorelSumAlong`: `s` is the Laplace integral of the continued transform along
  the ray of direction `θ`, counted from `τ`.
* `PowerSeries.HasBorelSum`: the case `θ = 0`.
* `PowerSeries.HasUpperLateralBorelSum`, `PowerSeries.HasLowerLateralBorelSum`: the common value
  of the sums for all small positive, respectively negative, `θ`.
* `PowerSeries.IsResurgent`: continuation of the transform outside a closed discrete set.

## Implementation notes

Borel sums are relations between a series, the variable and the value, as they need not exist.
The Laplace integral is the limit of the integrals over finite intervals, so absolute convergence
is not asked.  The continuation enters only by its values on the ray, where it is unique by the
identity theorem, so the sum is unique too.
-/

open Filter

open scoped Nat Topology unitInterval

namespace PowerSeries

/-- The **Borel transform** of a formal power series `∑ aₙ τⁿ`: the series `∑ (aₙ / n!) ζⁿ`.

See more: ggm-resurgent-structure-quantum p.11
Convention: the constant term is kept and `aₙ` is divided by `n!`, not by `(n - 1)!`. -/
noncomputable def borelTransform (f : PowerSeries ℂ) : PowerSeries ℂ :=
  mk fun n => coeff n f / (n ! : ℂ)

/-- The Borel transform as a series of multilinear maps, for the notions of analysis. -/
noncomputable def borelSeries (f : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => coeff n (borelTransform f)

/-- A formal power series is **Gevrey of order 1** when `|aₙ| ≤ C^(n+1) n!` for some constant `C`
and all `n`; equivalently its Borel transform has positive radius of convergence.

See more: ggm-resurgent-structure-quantum p.11 -/
def IsGevreyOne (f : PowerSeries ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖coeff n f‖ ≤ C ^ (n + 1) * (n ! : ℝ)

/-- `s` is the **Borel sum of `f` at `τ` in direction `θ`**: with `u = e^{iθ}`, the Borel transform
of `f` converges near `0` to a function that continues analytically along the ray
`{t u τ | t ≥ 0}`, to `g`, and `∫₀ᴿ u e^{-ut} g(t u τ) dt` tends to `s` as `R → ∞`, that is `s`
is the integral of `e^{-ζ} g(ζ τ)` over the ray from `0` to `e^{iθ} ∞`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasBorelSumAlong (f : PowerSeries ℂ) (τ : ℂ) (θ : ℝ) (s : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries f) 0 ∧
    (∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp θ * τ)) ∧
    Tendsto
      (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        (Circle.exp θ : ℂ) * Complex.exp (-(t * Circle.exp θ)) * g (t * Circle.exp θ * τ))
      atTop (𝓝 s)

/-- `s` is the **Borel sum** of `f` at `τ`: the Borel transform of `f` converges near `0`,
continues analytically along the ray through `τ` to `g`, and `∫₀^∞ e^{-ζ} g(ζ τ) dζ = s`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasBorelSum (f : PowerSeries ℂ) (τ s : ℂ) : Prop :=
  HasBorelSumAlong f τ 0 s

/-- `s` is the **upper lateral Borel sum** `s₊(f)(τ)`: the Borel sum in the direction `θ` is `s`
for all sufficiently small `θ > 0`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasUpperLateralBorelSum (f : PowerSeries ℂ) (τ s : ℂ) : Prop :=
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), HasBorelSumAlong f τ θ s

/-- `s` is the **lower lateral Borel sum** `s₋(f)(τ)`: the Borel sum in the direction `θ` is `s`
for all sufficiently small `θ < 0`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasLowerLateralBorelSum (f : PowerSeries ℂ) (τ s : ℂ) : Prop :=
  ∀ᶠ θ in 𝓝[<] (0 : ℝ), HasBorelSumAlong f τ θ s

/-- An analytic continuation of the germ at `γ 0` with series `p` along the path `γ`: a family
of functions, the `t`-th analytic at `γ t`, neighbouring ones equal near the path. -/
def ContinuesAlong (p : FormalMultilinearSeries ℂ ℂ ℂ) (γ : C(I, ℂ)) : Prop :=
  ∃ g : I → ℂ → ℂ, HasFPowerSeriesAt (g 0) p (γ 0) ∧ (∀ t, AnalyticAt ℂ (g t) (γ t)) ∧
    ∀ t, ∀ᶠ s in 𝓝 t, g s =ᶠ[𝓝 (γ s)] g t

/-- A formal power series is **resurgent** when its Borel transform has positive radius of
convergence at `0` and there is a closed discrete set `Ω` of complex numbers such that the germ
of the transform at `0` continues analytically along every path that starts at `0` and
afterwards avoids `Ω`.

See more: ggm-resurgent-structure-quantum p.2 p.11
Convention: one closed discrete set `Ω`, possibly containing `0`, serves all paths (`Ω`-continuability); no type of singularity is prescribed. -/
def IsResurgent (f : PowerSeries ℂ) : Prop :=
  0 < (borelSeries f).radius ∧
    ∃ Ω : Set ℂ, IsClosed Ω ∧ IsDiscrete Ω ∧
      ∀ γ : C(I, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) → ContinuesAlong (borelSeries f) γ

end PowerSeries
