import Canon.Analysis.Complex.TopologicalRecursion.Variation.Covariant
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

namespace SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} (S : SpectralCurve X ι)

/-- The temperature `t_α = Res_α y dx` of a point `α` of the curve, the residue being taken in the
chart at `α`. It is `0` unless `α` is a pole of `y dx`.
See more: eynard-orantin-topological-recursion, §3.4.2, unnumbered, eq. (3-53).
Catalogue: qt-def-temperatures-at-poles-of-ydx. -/
def temperature (α : X) : ℂ :=
  residue (fun w => S.y ((extChartAt 𝓘(ℂ) α).symm w) *
    deriv (S.x ∘ (extChartAt 𝓘(ℂ) α).symm) w) (extChartAt 𝓘(ℂ) α α)

/-- A local parameter `z_α = 1/ζ` at a pole `α` of `y dx`: a holomorphic coordinate `ζ` centred at
`α` in which `x = ζ^{-d}` with `d ≥ 1` (`α` a pole of `x` of degree `d`: `z_α = x^{1/d}`), or
`x = x(α) + ζ` (`α` not a pole of `x` nor a branch point: `z_α = 1/(x - x(α))`), or
`x = x(α) + ζ²` (`α` a branch point: `z_α = 1/√(x - x(α))`). The normal form decides the case.
Note: the source (p. 19) lists the third alternative, the case of a pole of `y dx` at a branch
point. It is kept in the type as printed, but it cannot occur for a `SpectralCurve`: the same
source (p. 11) requires `y` to be analytic at the branch points with nonzero derivative there,
which `SpectralCurve` carries as `analyticAt_y_branchPoint` and `deriv_y_branchPoint_ne_zero`;
with `y` analytic at a branch point `α`, `y dx` has no pole there, so no `PoleLocalParameter`
has the third normal form.
See more: eynard-orantin-topological-recursion, §3.4.2, unnumbered, eq. (3-55)-(3-57).
Catalogue: qt-def-local-parameter-near-a-pole-of-ydx. -/
structure PoleLocalParameter (α : X) where
  /-- The coordinate `ζ = 1/z_α`. -/ chart : OpenPartialHomeomorph X ℂ
  /-- `ζ` is a holomorphic coordinate. -/
  mem_maximalAtlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  /-- `α` lies in the chart. -/ mem_source : α ∈ chart.source
  /-- `ζ(α) = 0`. -/ map_base : chart α = 0
  /-- `α` is a pole of `y dx`. -/ isPoleOfYdx : S.IsPoleOfYdx α
  /-- The normal form of `x` in `ζ`: `ζ^{-d}`, `x(α) + ζ` or `x(α) + ζ²`. -/
  normalForm : (∃ d : ℕ, 0 < d ∧ ∀ q ∈ chart.source, q ≠ α → S.x q = (chart q ^ d)⁻¹) ∨
    (∀ q ∈ chart.source, S.x q = S.x α + chart q) ∨
    (∀ q ∈ chart.source, S.x q = S.x α + chart q ^ 2)

namespace PoleLocalParameter

variable {S} {α : X} (L : S.PoleLocalParameter α)

/-- The local parameter `z_α(p) = 1/ζ(p)`, with a simple pole at `α` (junk value `0` there).
See more: eynard-orantin-topological-recursion, §3.4.2, unnumbered, eq. (3-55)-(3-57).
Catalogue: qt-def-local-parameter-near-a-pole-of-ydx. -/
def param (p : X) : ℂ := (L.chart p)⁻¹

/-- The potential `V_α(p) = Res_{q→α} y(q) dx(q) ln(1 - z_α(p)/z_α(q))`, the residue taken in `ζ`
at `q = ζ⁻¹(w)` (for small `w`, `z_α(p)/z_α(q)` is small and the principal logarithm is used).
See more: eynard-orantin-topological-recursion, §3.4.2, unnumbered, eq. (3-58)-(3-59).
Catalogue: qt-def-potential-and-moduli-of-a-pole. -/
def potential (p : X) : ℂ :=
  residue (fun w => S.y (L.chart.symm w) * deriv (S.x ∘ L.chart.symm) w *
    log (1 - L.param p / L.param (L.chart.symm w))) 0

/-- The moduli `t_{α,k} = -(1/k) Res_{q→α} y(q) dx(q) z_α(q)^{-k}` of the pole, the coefficients of
`V_α = Σ_{k≥1} t_{α,k} z_α^k` (from `ln(1 - u) = -Σ_{k≥1} u^k/k`); `t_{α,0} = 0`, as `V_α` has
no constant term.
See more: eynard-orantin-topological-recursion, §3.4.2, unnumbered, eq. (3-58)-(3-59).
Catalogue: qt-def-potential-and-moduli-of-a-pole. -/
def modulus (k : ℕ) : ℂ :=
  -(k : ℂ)⁻¹ * residue (fun w => S.y (L.chart.symm w) * deriv (S.x ∘ L.chart.symm) w *
    (L.param (L.chart.symm w))⁻¹ ^ k) 0

/-- The kernel `B_{α,k}(p) = -Res_{q→α} B(p, q) z_α(q)^k`, against `dx(p)`, for the Bergman kernel
`B` of the curve (`B(p, q) dx(q)` read in `ζ`). With the `κ`-modified kernel it is
`-poleModulusForm` when `ζ` is the coordinate.
See more: eynard-orantin-topological-recursion, §3.4, unnumbered, eq. (3-64).
Catalogue: qt-def-b-alpha-k-p-kernel. -/
def bergmanKernel (k : ℕ) (p : X) : ℂ :=
  -residue (fun w => S.bergman p (L.chart.symm w) * L.param (L.chart.symm w) ^ k *
    deriv (S.x ∘ L.chart.symm) w) 0

end PoleLocalParameter

variable [Fintype ι]

/-- The formal τ-function `Z_N(E) = e^{-N² F^{(0)} - F^{(1)}} exp(-Σ_{g≥2} F^{(g)} u^{g-1})`, a
formal power series in `u = N⁻²`, so that `ln Z_N(E) = -Σ_{g≥0} N^{2-2g} F^{(g)}`
(`logTauFunction`). `τB` (the Bergman τ-function) and `F₀ = F^{(0)}` are arguments as in
`freeEnergy`.
See more: eynard-orantin-topological-recursion, §1, eq. (1-1), p. 5.
Catalogue: qt-con-formal-power-series-z-n-e-associated-to-an-algebraic-curve. -/
def tauFunction (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (τB F₀ N : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (cexp (-(N ^ 2 * F₀) - S.freeEnergy κ τB F₀ 1)) *
    ((PowerSeries.exp ℂ).subst (PowerSeries.mk fun n =>
      if n = 0 then (0 : ℂ) else -S.freeEnergy κ τB F₀ (n + 1)) : PowerSeries ℂ)

end SpectralCurve

end TopologicalRecursion
