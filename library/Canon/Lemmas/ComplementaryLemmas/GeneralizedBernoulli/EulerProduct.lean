import Canon.NumberTheory.LSeries.DirichletValue
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Convergence of truncated Euler products

The product of the Euler factors at the primes up to `P` tends to the value of the `L`-function of a
Dirichlet character as `P` grows, wherever the real part of the argument is greater than one.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.tendsto_eulerProductUpTo`: this convergence.
* `ComplementaryLemmas.GeneralizedBernoulli.tendsto_eulerProductUpTo_natCast`: the case of an integer
  greater than one.
-/

open Filter Topology

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {N : ℕ} [NeZero N]

/-- The truncated Euler products converge to the value of the `L`-function. -/
theorem tendsto_eulerProductUpTo (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (χ.eulerProductUpTo s) atTop (𝓝 (χ.LFunction s)) := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (DirichletCharacter.LSeries_eulerProduct χ hs).comp (tendsto_add_atTop_nat 1)

/-- The truncated Euler products at an integer `n > 1` converge to the value of the
`L`-function. -/
theorem tendsto_eulerProductUpTo_natCast (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : 1 < n) :
    Tendsto (χ.eulerProductUpTo n) atTop (𝓝 (χ.LFunction n)) :=
  tendsto_eulerProductUpTo χ (by simpa using hn)

end ComplementaryLemmas.GeneralizedBernoulli
