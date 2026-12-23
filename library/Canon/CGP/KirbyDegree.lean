/-
The Kirby colours of a given degree of the unrolled quantum group of `sl(2)`.
-/
import Canon.CGP.KirbyColor

/-!
# Kirby colours of a degree

For an integer `r ≥ 2` and a complex number `γ` such that every `γ + k`, `k` in
`H_r = {1 - r, 3 - r, …, r - 1}`, lies in `(ℂ ∖ ℤ) ∪ rℤ`, the formal combination
`Ω_γ = ∑_{k ∈ H_r} d(γ + k) V_{γ + k}` of modules of the unrolled quantum group of `sl(2)` is the
Kirby colour of `γ`; its degree is the class of `γ` in `ℂ/2ℤ`.  A component of a surgery link
marked by a class of `ℂ/2ℤ` is coloured by any Kirby colour of that degree.

## Main definitions

* `CGP.IsKirbyColor r g Ω`: the combination `Ω` is a Kirby colour of degree `g`.
-/

namespace CGP

open QuantumGroup UnrolledSl2

/-- The formal combination `Ω` of weight modules of the unrolled quantum group of `sl(2)` at
`q = e^{iπ/r}`, `r ≥ 2`, is a **Kirby colour of degree `g`**, for a class `g` of `ℂ/2ℤ`: there is
a complex number `γ` of class `g` such that every `γ + k`, for `k` in
`H_r = {1 - r, 3 - r, …, r - 1}`, lies in `(ℂ ∖ ℤ) ∪ rℤ`, and

`Ω = Ω_γ = ∑_{k ∈ H_r} d(γ + k) V_{γ + k}`,

the combination in which the simple projective module `V_{γ + k}` has the coefficient
`d(γ + k)`, its modified dimension.

See more: bcgp-non-semisimple-tqft p.8
See more: bcgp-non-semisimple-tqft p.39
See more: bcgp-non-semisimple-tqft p.8
Convention: a relation between the degree and the combination: one degree has several Kirby colours, the `Ω_γ` of its representatives `γ`; for `r ≤ 1` nothing is a Kirby colour. -/
def IsKirbyColor (r : ℕ) [NeZero r] (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : WeightModuleB r →₀ ℂ) : Prop :=
  2 ≤ r ∧ ∃ γ : ℂ, (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g ∧
    (∀ k ∈ weightSet r, (∀ n : ℤ, γ + k ≠ n) ∨ ∃ m : ℤ, γ + k = m * r) ∧
    Ω = kirbyColor r γ

end CGP
