import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Filter

variable {α : Type*}

/-- A real-valued function `g` is *eventually positive* along `l` if `g x > 0` for all `x`
eventually along `l`. For `l = atTop` on `ℕ` or `ℝ`, this is the source's notion of a function
that is positive for all sufficiently large arguments. The values of `g` before the threshold
are unconstrained.
Regime: the source assumes `g` is defined on the non-negative integers or the non-negative reals;
here `g` is any real-valued function on any type and `l` is any filter; recovered by taking
`l = atTop` on `ℕ` or on `ℝ`, where only values at large `x` matter.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §3.1, prose (p. 50).
Catalogue: nt-def-eventually-positive-function. -/
def EventuallyPos (l : Filter α) (g : α → ℝ) : Prop :=
  ∀ᶠ x in l, 0 < g x

/-- Eventual positivity along `atTop` on a nonempty directed order (such as `ℕ` or `ℝ`) is the
source's wording: `g(x) > 0` for some `x₀` and all `x ≥ x₀`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §3.1, prose (p. 50).
Catalogue: nt-def-eventually-positive-function. -/
@[simp]
theorem eventuallyPos_atTop_iff [Nonempty α] [SemilatticeSup α] {g : α → ℝ} :
    EventuallyPos atTop g ↔ ∃ x₀, ∀ x ≥ x₀, 0 < g x :=
  eventually_atTop

end Filter

namespace Asymptotics

open Filter

variable {α : Type*}

/-- *Big-Omega* (Knuth): `f = Ω(g)` along `l` if `f x ≥ c g(x)` eventually along `l`, for some
`c > 0`. The source states it for eventually positive `g` (`Filter.EventuallyPos l g`), and then
`f` is eventually positive as well. The definition does not contain that hypothesis: statements
carry it, and nothing is claimed without it. If `g x ≤ 0` eventually, every eventually
non-negative `f` is `Ω(g)` by the definition, for instance `0 = Ω(0)` and `1 = Ω(-1)`. Unlike
Mathlib's `g =O[l] f`, the bound is on `f` itself and not on `‖f‖`. For example, `-x ≠ Ω(x)`.
Regime: the source assumes `f`, `g` on the non-negative integers or reals, `g` eventually
positive, and the bound for all sufficiently large `x`; here `f`, `g` are on any type, `g` is
arbitrary and the bound holds eventually along any filter `l`; recovered by taking `l = atTop`
on `ℕ` or `ℝ` and adding the hypothesis `Filter.EventuallyPos atTop g`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §3.1, prose (p. 50).
Catalogue: nt-def-big-omega-notation. -/
def IsBigOmega (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ x in l, c * g x ≤ f x

/-- *Big-Theta*: `f = Θ(g)` along `l` if `c g(x) ≤ f x ≤ d g(x)` eventually along `l`, for some
`c, d > 0`. The source states it for eventually positive `g` (`Filter.EventuallyPos l g`), and
then `f` is eventually positive too. The definition does not contain that hypothesis: statements
carry it, and nothing is claimed without it. For instance `0 = Θ(0)` and `-x = Θ(-x)` hold by
the definition. This is signed, unlike Mathlib's `f =Θ[l] g`, which compares norms:
`-x =Θ[atTop] x`, but `-x ≠ Θ(x)` here.
Regime: the source assumes `f`, `g` on the non-negative integers or reals, `g` eventually
positive, and both bounds for all sufficiently large `x`; here `f`, `g` are on any type, `g` is
arbitrary and both bounds hold eventually along any filter `l`; recovered by taking `l = atTop`
on `ℕ` or `ℝ` and adding the hypothesis `Filter.EventuallyPos atTop g`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §3.1, prose (p. 50).
Catalogue: nt-def-big-theta-notation. -/
def IsBigTheta (l : Filter α) (f g : α → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ x in l, c * g x ≤ f x ∧ f x ≤ d * g x

/-- *Soft-O*: `f = Õ(t)` along `l` if `f = O(t · poly(log₂ t))`, i.e. `f =O[l] t · P(log₂ t)` for
some real polynomial `P`. As in the source, `log` is to base 2. Substituting `log₂ = ln / ln 2`
turns a polynomial in `log₂ t` into a polynomial in `ln t`, so the base does not matter. `P = 1`
gives `O(t) ⊆ Õ(t)`. The source uses the notation for running times, with `t → ∞`. There
⸢`poly(log t)`⸣ can equally be read as `(log t) ^ k` for some `k`, and the two readings agree.
Nothing is claimed for other `t`: the definition takes the polynomial reading, the readings differ
when `t` does not tend to `∞`, and for `t x ≤ 0` the logarithm is Mathlib's convention
(`Real.logb 2 0 = 0`, `Real.logb 2 (-y) = Real.logb 2 y`).
See more: Agrawal–Kayal–Saxena, *PRIMES is in P*, §3, unnumbered, prose (p. 784).
Catalogue: nt-not-soft-o-notation. -/
def IsSoftO (l : Filter α) (f t : α → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, f =O[l] fun x ↦ t x * P.eval (Real.logb 2 (t x))

end Asymptotics
