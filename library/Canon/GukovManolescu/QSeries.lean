import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Series in rational powers of `q`

The coefficients `f_m(q)` of a Gukov–Manolescu series are monomials `2^{-c} q^Δ` times Laurent
series in `q` with integer coefficients; they live in the Hahn series `∑_e a_e q^e` with rational
exponents and rational coefficients.

## Main definitions

* `GukovManolescu.IsTwoPowerIntegral c Δ f`: `f` lies in `2^{-c} q^Δ ℤ((q))`.
* `GukovManolescu.ConvergesInUnitDisc f`: `f` converges for `0 < |q| < 1`.
* `GukovManolescu.evalExp f h`: the sum of `f` at `q = e^h`.
* `GukovManolescu.HasExpExpansion f a`: `∑ a_k h^k` is the asymptotic expansion of `f(e^h)` as
  `h → 0` through negative reals, `a_k` real.
-/

open Filter Asymptotics
open scoped Topology

namespace GukovManolescu

/-- The series `f` lies in `2^{-c} q^Δ ℤ((q))`, as each coefficient `f_m(q)` of a two-variable
series `F_K(x, q)` in `2^{-c} q^Δ ℤ[x^{1/2}, x^{-1/2}]((q))` does: there is a Laurent series `g`
with integer coefficients, so with finitely many negative powers, such that the coefficient of `f`
at `q^{Δ + a}` is `g_a / 2^c` for every integer `a`, and `f` has no other exponents. Equivalently,
`f` lies in `2^{-c} q^{Δ + n} ℤ[[q]]` for some integer `n`
(`Checks.TwoPowerSeries.isTwoPowerIntegral_iff_exists_powerSeries`).
All coefficients of a two-variable series satisfy this, with one lower bound for their exponents and
finitely many of them for each power of `q`, exactly when the whole series lies in
`2^{-c} q^Δ ℤ[x^{1/2}, x^{-1/2}]((q))` (`GukovManolescu.forall_isTwoPowerIntegral_iff`).

See more: gukov-manolescu-two-variable-series p.41
See more: gukov-manolescu-two-variable-series p.45
See more: gukov-manolescu-two-variable-series p.4
Convention: a condition on one coefficient `f_m(q)` of `x^{m/2}`: membership in `2^{-c} q^Δ ℤ((q))`, integral Laurent series rather than power series, so exponents lie in `Δ + ℤ`, bounded below, and only `Δ` modulo `ℤ` matters; a bound uniform in `m` (true for plumbed knots, false for mirrors) is no part of it. -/
def IsTwoPowerIntegral (c : ℕ) (Δ : ℚ) (f : HahnSeries ℚ ℚ) : Prop :=
  ∃ g : LaurentSeries ℤ, (∀ a : ℤ, f.coeff (Δ + a) = (g.coeff a : ℚ) / 2 ^ c) ∧
    ∀ e : ℚ, f.coeff e ≠ 0 → ∃ a : ℤ, e = Δ + a

/-- The series `f` converges for `0 < |q| < 1`: for every real `r` between `0` and `1` the sum
`∑_e |a_e| r^e` is finite, `a_e` the coefficient of `q ^ e`.  For `q^Δ (a₀ + a₁ q + ⋯)` this is
convergence at every complex `q` of the disc (`GukovManolescu.convergesInUnitDisc_iff_tendsto`).

See more: park-large-color-r p.2
Convention: convergence is absolute, which for a Laurent series in `q` (times a power of `q`) is the same as convergence in the punctured disc. -/
def ConvergesInUnitDisc (f : HahnSeries ℚ ℚ) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun e : ℚ => (f.coeff e : ℝ) * r ^ (e : ℝ)

/-- The sum `∑_e a_e e^{e h}` of the series `f = ∑_e a_e q^e` at `q = e^h`, for `h` real or
complex; a power `q^Δ` is read as `e^{Δ h}`. Where the terms are summable the sum has this value:
`GukovManolescu.hasSum_evalExp`. These values determine a series that converges in the unit disc
(`GukovManolescu.eq_of_evalExp_eq`).

See more: gukov-manolescu-two-variable-series p.6
Convention: the value is meant where the sum converges absolutely, and is `0` elsewhere. -/
noncomputable def evalExp {𝕜 : Type*} [RCLike 𝕜] (f : HahnSeries ℚ ℚ) (h : 𝕜) : 𝕜 :=
  ∑' e : ℚ, (f.coeff e : 𝕜) * NormedSpace.exp ((e : 𝕜) * h)

/-- The formal series `∑_k a_k h^k` is the **asymptotic expansion of `f(e^h)`** as `h → 0` through
negative reals: `f` converges at `q = e^h` for all negative `h` near `0`, and for every `N` the
difference `f(e^h) - ∑_{k<N} a_k h^k` is `O(h^N)` there. A series has at most one such expansion
(theorem `FurtherNotions.BorelRay.eq_of_hasExpExpansion`). If `f` is the Borel resummation of
`∑_k a_k h^k`, as in the source, it has this expansion
(`AdditionalLemmas.KnotSeries.IsBorelResummation.hasExpExpansion`).

See more: gukov-manolescu-two-variable-series p.6
Convention: the limit `h → 0` is taken from the side `h < 0`, where `|q| < 1`, and the asymptotic expansion is Poincaré's, with real coefficients, as rational series can have irrational expansions. -/
def HasExpExpansion (f : HahnSeries ℚ ℚ) (a : ℕ → ℝ) : Prop :=
  (∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∧
    ∀ N : ℕ, (fun h : ℝ => evalExp f h - ∑ k ∈ Finset.range N, a k * h ^ k)
      =O[𝓝[<] (0 : ℝ)] fun h : ℝ => h ^ N

end GukovManolescu
