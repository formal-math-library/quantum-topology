/-
The Kirby colours of the unrolled quantum group of `sl(2)` and the constants `Δ₊`, `Δ₋`.
-/
import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.UnrolledSimple
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Kirby colours and the constants `Δ₊`, `Δ₋`

Let `r ≥ 2` be an integer not divisible by `4` and `q = e^{iπ/r}`. The surgery invariants of
Costantino, Geer and Patureau-Mirand colour the components of a surgery link by *Kirby colours*,
formal linear combinations of the modules `V_β` of one degree weighted by their modified
dimensions, and divide by powers of two constants `Δ₊` and `Δ₋`, one for each positive and each
negative eigenvalue of the linking matrix.

## Main definitions

* `CGP.weightSet r`: the set `H_r = {1 - r, 3 - r, …, r - 1}`.
* `CGP.kirbyColor r α`: the Kirby colour `Ω_α = ∑_{k ∈ H_r} d(α + k) V_{α + k}`.
* `CGP.deltaPlus r`, `CGP.deltaMinus r`: the constants `Δ₊` and `Δ₋`.
-/

namespace CGP

open QuantumGroup UnrolledSl2

/-- The set `H_r = {1 - r, 3 - r, …, r - 3, r - 1}`: the `r` integers `1 - r + 2 j` with
`0 ≤ j < r`. -/
def weightSet (r : ℕ) : Finset ℤ :=
  (Finset.range r).image fun j : ℕ => 1 - (r : ℤ) + 2 * j

/-- The Kirby colour `Ω_α = ∑_{k ∈ H_r} d(α + k) V_{α + k}` of the unrolled quantum group of
`sl(2)` at `q = e^{iπ/r}`: the formal linear combination of the modules `V_{α + k}`, for `k` in
`H_r = {1 - r, 3 - r, …, r - 1}`, in which `V_{α + k}` has the coefficient `d(α + k)`, its
modified dimension. All these modules have the degree of `α` in `ℂ / 2ℤ`, which is called the
degree of `Ω_α`; the Kirby colours of a given degree are the `Ω_{α + 2 m}` for integers `m`.

Colouring a component `K` of a link by `Ω_α` means taking the linear combination, with the
coefficients `d(α + k)`, of the values obtained when `K` is coloured by the modules `V_{α + k}`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: a formal linear combination of modules is a finitely supported function from the objects of `WeightModuleB r` to `ℂ`; the sources take `α` in `ℂ ∖ ℤ`; the same sum is written for every `α`, and for an integer `α` it is not a Kirby colour. -/
noncomputable def kirbyColor (r : ℕ) (α : ℂ) : WeightModuleB r →₀ ℂ :=
  ∑ k ∈ weightSet r, Finsupp.single (typicalModule r (α + k)) (modifiedDim r (α + k))

/-- The constant `Δ₊` of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, for `r` not
divisible by `4`: with `λ = √r' / r²`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`,
and with `s` in `{1, 2, 3}` congruent to `r` modulo `4`,

`λ Δ₊ = q^{-3/2} e^{-i(s+1)π/4}`.

It is the complex conjugate of `Δ₋`, and the scalar of the picture of `Δ₋` with the framing
`+1`: a circle with framing `+1` around a strand coloured by a module `V_β` of generic degree,
linked with the strand as in the picture of `Δ₋` and coloured by a Kirby colour of the opposite
degree, acts on the strand as `Δ₊` times the inverse of the twist of `V_β`.

See more: bcgp-non-semisimple-tqft p.9
See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: the closed formula of the sources, not the encircling scalar; for `r` divisible by `4`, outside the range of the first source, the value is `0`, as in formula (9) of the second. -/
noncomputable def deltaPlus (r : ℕ) : ℂ :=
  if 4 ∣ r then 0 else
    (r : ℂ) ^ 2 / (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) *
      (qPow r (-3 / 2) * Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)))

/-- The constant `Δ₋` of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, for `r` not
divisible by `4`: with `λ = √r' / r²`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`,
and with `s` in `{1, 2, 3}` congruent to `r` modulo `4`,

`(λ Δ₋)⁻¹ = q^{-3/2} e^{-i(s+1)π/4}`, that is, `λ Δ₋ = q^{3/2} e^{i(s+1)π/4}`.

Equivalently `Δ₋ = i (rq)^{3/2}`, `(i - 1) (rq)^{3/2}`, `-(rq)^{3/2}` for `r` congruent to `1`,
`2`, `3` modulo `4`, where `(rq)^{3/2} = r √r e^{3πi/(2r)}`. It is the scalar left when a circle
with framing `-1` coloured by a Kirby colour is removed from around a strand coloured by a module
`V_β` of the same generic degree: such a circle acts on the strand as `Δ₋` times the twist of
`V_β`.

See more: bcgp-non-semisimple-tqft p.9
See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: the closed formula of the sources, not the encircling scalar; for `r` divisible by `4`, outside the range of the first source, the value is `0`, as in formula (9) of the second. -/
noncomputable def deltaMinus (r : ℕ) : ℂ :=
  if 4 ∣ r then 0 else
    (r : ℂ) ^ 2 / (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) *
      (qPow r (3 / 2) * Complex.exp (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4))

end CGP
