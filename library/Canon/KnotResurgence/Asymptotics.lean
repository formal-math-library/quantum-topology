/-
The series of the trivial connection and the asymptotic series of the Kashaev invariant.
-/
import Canon.ColoredJones.OfLink
import Canon.Kashaev.OfLink
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Asymptotic series of the coloured Jones polynomials

## Main definitions

* `ColoredJones.IsTrivialConnectionSeries`: the expansion at the trivial connection.
* `Kashaev.HasAsymptoticSeries`: an asymptotic expansion of the Kashaev invariant.
-/

noncomputable section

open scoped Manifold Real Nat

open Filter

namespace ColoredJones

/-- `f` is **the series of the trivial connection** of the knot `K`: for each `k` there is a
polynomial `P` whose value at `N ≥ 1` is the coefficient of `hᵏ` in `J_N(K; e^h)`, and the `k`-th
coefficient of `f` is `P 0`. Every knot has exactly one such series, by
`ColoredJones.existsUnique_isTrivialConnectionSeries`. It is the Habiro series of the knot at
`q = e^h`, by `ColoredJones.isTrivialConnectionSeries_iff_habiroSeries`.

See more: standard textbooks
Convention: the Melvin–Morton–Rozansky expansion at colour `0`, the Habiro series at `q = e^h`; `J_N` is normalised to `1` on the unknot and `T = q^{1/4}`. -/
def IsTrivialConnectionSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : PowerSeries ℂ) : Prop :=
  ∀ k : ℕ, ∃ P : Polynomial ℂ, PowerSeries.coeff k f = P.eval 0 ∧
    ∀ N : ℕ, 1 ≤ N → P.eval (N : ℂ) =
      (ofLink K N).coeff.sum fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ)

end ColoredJones

namespace Kashaev

/-- `a` grows like `N^(3/2) exp (N V / (2 π i))` times a power series in `1/N` with non-zero
constant term: the quotient is `∑ₖ fₖ N⁻ᵏ` up to any order, and `f₀ ≠ 0`. -/
def HasExponentialExpansion (a : ℕ → ℂ) (V : ℂ) (f : PowerSeries ℂ) : Prop :=
  PowerSeries.coeff 0 f ≠ 0 ∧
  ∀ M : ℕ, (fun N : ℕ =>
      a N / ((N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * V / (2 * π * Complex.I))) -
        ∑ k ∈ Finset.range M, PowerSeries.coeff k f * ((N : ℂ)⁻¹) ^ k)
    =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ M

/-- The Kashaev invariant of `K` **has the asymptotic series** `f` with exponent `V`: as `N → ∞`,
`⟨K⟩_N ∼ N^(3/2) exp (N V / (2 π i)) f(1/N)` to all orders, the constant term of `f` being
non-zero, so that this exponential gives the growth of the invariant. A knot has at most one series,
and one exponent modulo `4π²`, by theorem `Kashaev.HasAsymptoticSeries.unique`.

See more: ggm-resurgent-structure-quantum p.8
See more: dimofte-garoufalidis-quantum-content-gluing p.2
Convention: `τ = 1/N`, and `f` includes the constant prefactor, which is an exponential in the second source and so is not `0`. -/
def HasAsymptoticSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (V : ℂ) (f : PowerSeries ℂ) : Prop :=
  HasExponentialExpansion (ofLink K) V f

end Kashaev

end
