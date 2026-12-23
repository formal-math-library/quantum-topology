/-
Stable sequences of Laurent series in `q` and their limits, in the `q`-adic sense.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stable sequences of Laurent series

A sequence `f 0, f 1, …` of Laurent series in `q` converges when every coefficient is eventually
constant, uniformly below any given degree.  It is `k`-stable when it is approximated, up to an
error that tends to zero after division by `q ^ (k * (n + 1))`, by a combination of the powers
`q ^ (j * (n + 1))`, `j ≤ k`, with fixed Laurent series as coefficients, and stable when it is
`k`-stable for every `k`.

## Main definitions

* `QSeries.QTendsto f g`: the sequence `f` converges to `g`.
* `QSeries.stabilityRemainder f Φ k n`: the error of the approximation of order `k`.
* `QSeries.IsKStable f k`, `QSeries.IsStableWith f Φ`, `QSeries.IsStable f`.
-/

open Filter

open scoped LaurentSeries

namespace QSeries

variable {R : Type*} [Ring R]

/-- The sequence `f` of Laurent series tends to `g` in the `q`-adic topology: for every degree
`d`, the difference `f n - g` has no coefficient below `d` for all sufficiently large `n`.

See more: garoufalidis-le-nahm-sums p.4
Convention: a bound below on the degrees of all `f n` together is a consequence, as each series has one and almost all of them agree with `g` below any given degree; the coefficients may be in any ring. -/
def QTendsto (f : ℕ → R⸨X⸩) (g : R⸨X⸩) : Prop :=
  ∀ d : ℤ, ∀ᶠ n in atTop, ∀ i < d, (f n).coeff i = g.coeff i

/-- The error of order `k` at the place `n` of the approximation of `f` by `Φ`:
`q ^ (-k * (n + 1)) * (f n - ∑ j ∈ [0, k], Φ j * q ^ (j * (n + 1)))`, the expression whose limit
is required to be `0` in the definition of `k`-stability.

See more: garoufalidis-le-nahm-sums p.4
Convention: defined for Laurent series over any ring and any candidate sequence `Φ`. -/
noncomputable def stabilityRemainder (f Φ : ℕ → R⸨X⸩) (k n : ℕ) : R⸨X⸩ :=
  HahnSeries.single (-((k * (n + 1) : ℕ) : ℤ)) 1 *
    (f n - ∑ j ∈ Finset.range (k + 1), Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)

/-- The sequence `f` is `k`-stable: there are Laurent series `Φ 0, …, Φ k` for which
`q ^ (-k * (n + 1)) * (f n - ∑ j ∈ [0, k], Φ j * q ^ (j * (n + 1)))` tends to `0` as `n → ∞`.

See more: garoufalidis-le-nahm-sums p.4
Convention: the source's series are power series with integer coefficients; Laurent series over any ring are allowed, and only the values of `Φ` at `0, …, k` matter. -/
def IsKStable (f : ℕ → R⸨X⸩) (k : ℕ) : Prop :=
  ∃ Φ : ℕ → R⸨X⸩, QTendsto (stabilityRemainder f Φ k) 0

/-- The sequence `f` is stable with the limits `Φ 0, Φ 1, …`: for every `k` the series
`Φ 0, …, Φ k` exhibit it as `k`-stable, so that `Φ k` is its `k`-limit.

See more: garoufalidis-le-nahm-sums p.4
Convention: one sequence of limits serves all `k` at once. -/
def IsStableWith (f Φ : ℕ → R⸨X⸩) : Prop :=
  ∀ k, QTendsto (stabilityRemainder f Φ k) 0

/-- The sequence `f` is stable: it is `k`-stable for every `k`.

See more: garoufalidis-le-nahm-sums p.4 -/
def IsStable (f : ℕ → R⸨X⸩) : Prop :=
  ∀ k, IsKStable f k

end QSeries
