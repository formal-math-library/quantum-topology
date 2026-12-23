import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Dynamics.Newton
import Mathlib.Order.Lattice.Nat

namespace GenContFract

variable {K : Type*}

section Bracket

variable [DivisionRing K]

/-- The continued fraction `[a₀, a₁, …, aₘ]` written in the bracket notation: head `a₀`, then
partial numerators `1` and partial denominators the entries of `l = [a₁, …, aₘ]`, terminating after
them. No sign condition is imposed: the notation is also used with `a₁ = 0` (§5.4.2).
See more: Stein, *Elementary Number Theory*, §5.1, unnumbered, prose.
Catalogue: nt-not-continued-fraction-bracket-notation. -/
def ofList (a₀ : K) (l : List K) : GenContFract K :=
  ⟨a₀, Stream'.Seq.ofList (l.map (Pair.mk 1))⟩

/-- The value of the finite continued fraction `[a₀, a₁, …, aₘ] = a₀ + 1/(a₁ + 1/(⋯ + 1/aₘ))`, the
nested fraction itself (the `m`-th truncation `convs'`), with `[a₀] = a₀`.
See more: Stein, *Elementary Number Theory*, §5.1, unnumbered, prose.
Catalogue: nt-not-continued-fraction-bracket-notation. -/
def evalList (a₀ : K) (l : List K) : K :=
  (ofList a₀ l).convs' l.length

end Bracket

/-- A continued fraction is *simple* (in Stein's and Milne's sense) when its head `a₀` and all its
partial denominators `a₁, a₂, …` are integers. A simple continued fraction is a `c : ContFract K`
(numerators `1`, entries `aᵢ > 0` for `i ≥ 1`) with `(c : GenContFract K).HasIntegerTerms`.
Mathlib's `SimpContFract` (all numerators `1`) is a different notion.
See more: Stein, *Elementary Number Theory*, Definition 5.2.2.
Original citation: Milne, Algebraic Number Theory, p. 91.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 5.2.2; de
Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, 5.4.
Catalogue: nt-def-simple-continued-fraction. -/
def HasIntegerTerms [IntCast K] (g : GenContFract K) : Prop :=
  (∃ z : ℤ, g.h = z) ∧ ∀ (n : ℕ) (b : K), g.partDens.get? n = some b → ∃ z : ℤ, b = z

/-- `h` is a period of the infinite continued fraction `g`: `h > 0` and the terms satisfy
`aₙ = aₙ₊ₕ` for all sufficiently large `n`. A terminating `g` has no period.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
def IsPeriod (g : GenContFract K) (h : ℕ) : Prop :=
  ¬ g.Terminates ∧ 0 < h ∧ ∃ N : ℕ, ∀ n, N ≤ n → g.s.get? (n + h) = g.s.get? n

/-- A continued fraction is *periodic* (eventually periodic) when it is infinite and has a period.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
def IsPeriodic (g : GenContFract K) : Prop :=
  ∃ h, g.IsPeriod h

/-- The period of a periodic continued fraction: its least period. It is `0` (junk value) when `g`
is not periodic.
See more: Stein, *Elementary Number Theory*, Definition 5.5.3 (Periodic Continued Fraction).
Catalogue: nt-def-periodic-continued-fraction. -/
noncomputable def period (g : GenContFract K) : ℕ :=
  sInf {h | g.IsPeriod h}

section ExpOne

variable (K) [DivisionRing K]

/-- The continued fraction of `e` re-indexed as `[1, 0, 1, 1, 2, 1, 1, 4, 1, 1, 6, …]`, so that
`a₀ = 1`, `a₃ₖ₊₁ = 2k`, `a₃ₖ₊₂ = a₃ₖ₊₃ = 1` (the sign convention relaxed to allow `a₁ = 0`).
See more: Stein, *Elementary Number Theory*, §5.4.2, prose.
Catalogue: nt-con-integer-sequences-x-n-y-n-for-the-continued-fraction-of-e. -/
def expOneShifted : GenContFract K :=
  ⟨1, Stream'.Seq.ofStream fun j ↦ Pair.mk 1 (if j % 3 = 0 then ((2 * (j / 3) : ℕ) : K) else 1)⟩

/-- The sequence `xₙ = p₃ₙ`, the numerators of every third convergent of `expOneShifted`.
See more: Stein, *Elementary Number Theory*, §5.4.2, prose.
Catalogue: nt-con-integer-sequences-x-n-y-n-for-the-continued-fraction-of-e. -/
def expOneNum (n : ℕ) : K :=
  (expOneShifted K).nums (3 * n)

/-- The sequence `yₙ = q₃ₙ`, the denominators of every third convergent of `expOneShifted`.
See more: Stein, *Elementary Number Theory*, §5.4.2, prose.
Catalogue: nt-con-integer-sequences-x-n-y-n-for-the-continued-fraction-of-e. -/
def expOneDen (n : ℕ) : K :=
  (expOneShifted K).dens (3 * n)

end ExpOne

end GenContFract
