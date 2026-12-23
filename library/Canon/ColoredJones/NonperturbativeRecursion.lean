/-
Determinations on the A-polynomial curve and all-order asymptotic expansions.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Determinations and expansions

To compare the coloured Jones polynomials with a function on the A-polynomial curve one chooses a
sheet of `m` over the values `exp u` and branches of the logarithms, a determination.  The
comparison is by asymptotic expansions with bounded coefficients, which may depend on `N`.

## Main definitions

* `ColoredJones.Determination m ℓ`: a determination on the curve.
* `ColoredJones.HasAllOrderExpansion`: expansions to all orders.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff Real

namespace ColoredJones

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A determination, the triple of component, sheet and logarithms.  A sheet of the covering by `m²`
with branches of the two logarithms is one (`ColoredJones.exists_determination_of_sheet`), and the
points of each one form such sheets (`ColoredJones.Determination.isSheet_image`).

The component is the argument, the Riemann surface `X` with its functions `m`, `ℓ`.  On it are
chosen a sheet of the covering by `u = log m`, that is an open simply connected set on which some
branch of `log m` is one to one and has no critical point; over the values of `u` in a domain
`range` the point `point u` of the sheet above `exp u`; and on the sheet, in which the integrals of
`log ℓ du` are taken, a branch `logL` of `log ℓ`.

See more: borot-eynard-all-order-asymptotics p.34
Convention: the component is the argument (X, m, ℓ), soundly generalised to any Riemann surface with two functions, no relation asked; a sheet is open, simply connected, log m is a global coordinate and log ℓ continuous on it, it holds all paths of integration; u runs over an open connected non-empty domain. -/
structure Determination [IsManifold 𝓘(ℂ) ω X] (m ℓ : X → ℂ) where
  /-- The part of the curve that is used. -/
  sheet : Set X
  /-- It is open. -/
  isOpen_sheet : IsOpen sheet
  /-- It is simply connected. -/
  isSimplyConnected_sheet : IsSimplyConnected sheet
  /-- `log m` is a coordinate on it. -/
  sheet_regular : sheet ⊆ logRegularSet m
  /-- It is so globally: a branch of `log m` is one to one on the sheet.  The default proof is the
  one for the plane with `m = exp`. -/
  exists_log : ∃ L : X → ℂ, ContinuousOn L sheet ∧ InjOn L sheet ∧
      ∀ p ∈ sheet, Complex.exp (L p) = m p := by
    exact ⟨id, continuousOn_id, fun _ _ _ _ h => h, fun _ _ => rfl⟩
  /-- The branch of `log ℓ`. -/
  logL : X → ℂ
  /-- It is continuous. -/
  continuousOn_logL : ContinuousOn logL sheet
  /-- It is a logarithm. -/
  exp_logL : ∀ p ∈ sheet, Complex.exp (logL p) = ℓ p
  /-- The values of `u`. -/
  range : Set ℂ
  /-- They form an open set. -/
  isOpen_range : IsOpen range
  /-- It is connected. -/
  isConnected_range : IsConnected range
  /-- The point over `u`. -/
  point : ℂ → X
  /-- It is continuous. -/
  continuousOn_point : ContinuousOn point range
  /-- It lies over `exp u` on the sheet. -/
  point_mem : ∀ u ∈ range, point u ∈ sheet ∧ m (point u) = Complex.exp u

/-- The numbers `f N` have the expansion `f N ∼ a N ∑_χ S N χ (h N)^χ` to all orders as `N → ∞`,
in the regime `h N → 0`: each coefficient is bounded for large `N`, and for every `M` the
difference from the sum up to `χ = M` is at most a constant times `|a N| |h N|^(M+1)` for large `N`.
The coefficients may depend on `N`. These are the asymptotic expansions of Poincaré, the error of
every partial sum being small against its last term, by
`ColoredJones.hasAllOrderExpansion_iff_isLittleO`. Where `a` and `h` do not vanish, a series that
does not depend on `N` is unique, by `ColoredJones.HasAllOrderExpansion.series_eq`. An expansion in
the exponent, `f N ∼ a N exp (∑_χ j N χ (h N)^χ)` with `χ ≥ 1` as in the volume conjecture, is one
with the exponential of the power series: `ColoredJones.hasAllOrderExpansion_exp_iff`.

See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.32
Convention: a generalised expansion in Erdélyi's sense: coefficients may vary with N, as the theta functions in them do, and are to be bounded, as else it says little; for a fixed series it is Poincaré's, with unique coefficients where `a`, `h` do not vanish. -/
def HasAllOrderExpansion (f a h : ℕ → ℂ) (S : ℕ → PowerSeries ℂ) : Prop :=
  Tendsto h atTop (𝓝 0) ∧
    (∀ χ : ℕ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (S N)‖ ≤ E) ∧ ∀ M : ℕ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
    ‖f N - a N * ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ‖ ≤
      E * ‖a N‖ * ‖h N‖ ^ (M + 1)

end ColoredJones

end
