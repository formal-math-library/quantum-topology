/-
Plethystic exponentials of families of rational functions, as in the factorisations that define
Donaldson–Thomas and LMOV invariants.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Plethystic exponentials

For a family `f` indexed by the exponents of several variables the exponent of the factorisation
is `∑_{s ≥ 1} ∑_{d ≠ 0} (1/s) ψ_s (f d) x ^ (s d) / (q ^ (-s) - q ^ s)`.

* `KnotsQuivers.plethysticSum ψ q f`: this series.
* `KnotsQuivers.plethysticExp ψ q f`: its exponential.
-/

noncomputable section

namespace KnotsQuivers

variable {K : Type*} [Field K] {σ : Type*}

open scoped Classical in
/-- The series `∑_{s ≥ 1} ∑_{d ≠ 0} (1/s) ψ_s (f d) x ^ (s d) / (q ^ (-s) - q ^ s)`. Its
coefficient at `n` is the sum over the positive integers `s` dividing every entry of `n`; there
are finitely many for `n ≠ 0`, and the coefficient at `0` is `0`. -/
def plethysticSum (ψ : ℕ → K →+* K) (q : K) (f : (σ →₀ ℕ) → K) : MvPowerSeries σ K := fun n =>
  ∑ s ∈ Finset.Icc 1 n.degree with ∀ i, s ∣ n i,
    (s : K)⁻¹ * ψ s (f (n.mapRange (· / s) (Nat.zero_div s))) / ((q ^ s)⁻¹ - q ^ s)

/-- The series `Exp ((q⁻¹ - q)⁻¹ ∑_{d ≠ 0} f d x ^ d)`, that is
`exp (∑_{s ≥ 1} ∑_{d ≠ 0} (1/s) ψ_s (f d) x ^ (s d) / (q ^ (-s) - q ^ s))`: the plethystic
exponential with the denominator of the factorised series of a quiver inside, `Exp` itself being
`KnotsQuivers.adamsExp`. The member `f 0` plays no part.

See more: krss-knots-quivers-correspondence p.11
See more: krss-knots-quivers-correspondence p.7
Convention: the denominator is `q ^ (-s) - q ^ s`; `ψ_s` is any endomorphism with `ψ_s q = q ^ s` for `s ≥ 1`, in the source raising all variables to the `s`-th power; `x ^ d` goes to `x ^ (s d)`; where a denominator vanishes the term is zero, which does not occur for `q` a variable. -/
def plethysticExp [CharZero K] (ψ : ℕ → K →+* K) (q : K) (_hψ : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (f : (σ →₀ ℕ) → K) : MvPowerSeries σ K :=
  (PowerSeries.exp K).subst (plethysticSum ψ q f)

end KnotsQuivers
