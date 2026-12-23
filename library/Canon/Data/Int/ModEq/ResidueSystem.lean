import Canon.Data.Int.ModEq.Elementary
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Lattice.Nat
import Mathlib.FieldTheory.RatFunc.Basic

namespace Int

/-- A complete set of residues modulo `n`: a set `R` of integers containing exactly one
representative of each residue class modulo `n`, i.e. reduction `a ↦ (a : ZMod n)` maps `R`
bijectively onto `ℤ/nℤ`. For `n ≥ 1` this says `R` has `n` elements with pairwise distinct
reductions modulo `n`, e.g. `{0, 1, …, n − 1}`, or `{0, 1, −1, 2, −2}` for `n = 5`. For `n = 0`
the only complete set of residues is `ℤ`.
See more: Stein, Elementary Number Theory, Definition 2.1.11.
Catalogue: nt-def-complete-set-of-residues. -/
def IsCompleteResidueSystem (n : ℕ) (R : Set ℤ) : Prop :=
  Set.BijOn (fun a : ℤ => (a : ZMod n)) R Set.univ

/-- Stein's `δ(n, m)` modulo `p`: the integer `1` if `n ≡ m (mod p)` and `0` otherwise, the
indicator of congruence modulo `p`. Stein fixes a prime `p`; here `p` is any integer, `p = 0`
giving the ordinary Kronecker delta and `p = ±1` the constant `1`.
See more: Stein, Elementary Number Theory, p. 85, unnumbered, prose (proof of Proposition 4.4.5).
Catalogue: nt-not-kronecker-delta. -/
def deltaMod (p n m : ℤ) : ℤ :=
  if n ≡ m [ZMOD p] then 1 else 0

end Int

namespace Rat

/-- The integer points `(a, b) ∩ ℤ = {x ∈ ℤ : a < x < b}` of the open interval with rational
endpoints `a, b`; both endpoints are excluded, and the set is empty when `b ≤ a`. Its number of
elements `#((a, b) ∩ ℤ)` is `(intPointsIoo a b).ncard`.
See more: Stein, Elementary Number Theory, §4.3.1, unnumbered, prose.
Catalogue: nt-not-notation-for-integer-points-in-an-open-interval. -/
def intPointsIoo (a b : ℚ) : Set ℤ :=
  (fun x : ℤ => (x : ℚ)) ⁻¹' Set.Ioo a b

end Rat

namespace RatFunc

open Polynomial

variable {K : Type*} [Field K]

/-- The fraction `g / h` of polynomials over the field `K` is an expression of the rational
function `r ∈ K(X)` in lowest terms: `h ≠ 0`, `gcd(g, h) = 1` (i.e. `g` and `h` are coprime) and
`g / h = r` in `K(X)`. Every `r` has such an expression, unique up to multiplying `g` and `h` by
the same unit of `K[X]`; no normalisation of `h` (such as monic) is imposed.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §16.3, unnumbered
(rational functions, lowest terms).
Catalogue: nt-def-fraction-in-lowest-terms-2. -/
def IsLowestTerms (r : RatFunc K) (g h : K[X]) : Prop :=
  h ≠ 0 ∧ IsCoprime g h ∧ algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h = r

end RatFunc

namespace Function

variable {α : Type*}

/-- The sequence `f = (f 0, f 1, …)` is `(k, ℓ)`-periodic: `ℓ ≥ 1` and `f (n + ℓ) = f n` for every
`n ≥ k`. With the source's indexing `zᵢ = f (i − 1)`, this is the source's notion of a
`(k, ℓ)`-periodic sequence.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.6, unnumbered
(before Exercise 4.21).
Catalogue: nt-def-eventually-periodic-sequence. -/
def IsPeriodicFrom (f : ℕ → α) (k ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ n, k ≤ n → f (n + ℓ) = f n

/-- The sequence `f` is ultimately (eventually) periodic: it is `(k, ℓ)`-periodic for some pair
`(k, ℓ)` with `ℓ ≥ 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.6, unnumbered
(before Exercise 4.21).
Catalogue: nt-def-eventually-periodic-sequence. -/
def IsEventuallyPeriodic (f : ℕ → α) : Prop :=
  ∃ k ℓ, IsPeriodicFrom f k ℓ

/-- The period `ℓ*` of a sequence: the least `ℓ` such that `f` is `(k, ℓ)`-periodic for some `k`.
For an ultimately periodic sequence it is `≥ 1` and divides every valid `ℓ`; for a sequence that
is not ultimately periodic it is `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.6, unnumbered
(before Exercise 4.21).
Catalogue: nt-def-eventually-periodic-sequence. -/
noncomputable def eventualPeriod (f : ℕ → α) : ℕ :=
  sInf {ℓ | ∃ k, IsPeriodicFrom f k ℓ}

/-- The pre-period `k*` of a sequence: the least `k` such that `f` is `(k, ℓ)`-periodic for some
`ℓ`, the number of leading terms outside the periodic part. For a sequence that is not
ultimately periodic it is `0`; purely periodic sequences are `IsPurelyPeriodic`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.6, unnumbered
(before Exercise 4.21).
Catalogue: nt-def-eventually-periodic-sequence. -/
noncomputable def prePeriod (f : ℕ → α) : ℕ :=
  sInf {k | ∃ ℓ, IsPeriodicFrom f k ℓ}

/-- The sequence `f` is purely periodic: it is ultimately periodic with pre-period zero, i.e.
`(0, ℓ)`-periodic for some `ℓ ≥ 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.6, unnumbered
(before Exercise 4.21).
Catalogue: nt-def-eventually-periodic-sequence. -/
def IsPurelyPeriodic (f : ℕ → α) : Prop :=
  ∃ ℓ, IsPeriodicFrom f 0 ℓ

end Function
