import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic expansions with a uniform error bound

An expansion of a sequence of complex numbers, as its index `r` tends to infinity, into finitely
many oscillating terms `e^{2πi r c} r^d b (1 + a¹ r⁻¹ + a² r⁻² + ⋯)`, each truncation of which
approximates the sequence up to the order of the first omitted term.
-/

open scoped Real

open Filter Asymptotics

/-- The function `f` of a positive integer `r` has the asymptotic expansion
`f r ~ ∑ j, e^{2πi r c j} r^{d j} b j (1 + ∑_{e ≥ 1} a j e r^{-e})` as `r → ∞`, the index `j`
running over a nonempty finite set `J`: for every integer `E ≥ 0` the difference between `f r`
and the sum in which the series are truncated after `e = E` is `O(r^{D - E - 1})` as `r` tends
to infinity through the integers, where `D` is the greatest of the exponents `d j`. The series
in `e` are formal: nothing is asked of their convergence. The coefficients `a j 0` are not used,
and `f 0` does not matter.

See more: ohtsuki-problems-invariants p.106 -/
def HasUniformAsymptoticExpansion {J : Type*} [Fintype J] [Nonempty J] (f : ℕ → ℂ) (c d : J → ℝ)
    (b : J → ℂ) (a : J → ℕ → ℂ) : Prop :=
  ∀ E : ℕ, (fun r : ℕ => f r - ∑ j, Complex.exp (2 * π * Complex.I * r * c j) *
      ((r : ℝ) ^ d j : ℝ) * b j * (1 + ∑ e ∈ Finset.Icc 1 E, a j e * (r : ℂ) ^ (-(e : ℤ))))
    =O[atTop] fun r : ℕ => (r : ℝ) ^ (Finset.univ.sup' Finset.univ_nonempty d - E - 1)
