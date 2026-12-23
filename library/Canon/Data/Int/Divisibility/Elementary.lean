import Canon.Data.Int.GCD.Algorithm
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Order.Interval.Finset.Nat

namespace Int

/-- An integer `d` is a common divisor of the integers `a` and `b` when `d ∣ a` and `d ∣ b`.
Negative divisors count, and every integer is a common divisor of `0` and `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.2, unnumbered
(definition of common divisor).
Catalogue: nt-def-common-divisor. -/
def IsCommonDivisor (d a b : ℤ) : Prop :=
  d ∣ a ∧ d ∣ b

/-- The fraction `a / b` of integers is in lowest terms when `b ≠ 0` (so that `a / b` is a
fraction) and `gcd(a, b) = 1`. No sign is imposed on the denominator: `(-3) / (-4)` is in lowest
terms, as in the source; Mathlib's `ℚ` additionally normalises to `0 < q.den`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.3, unnumbered
(rational numbers, lowest terms).
Catalogue: nt-def-fraction-in-lowest-terms. -/
def IsInLowestTerms (a b : ℤ) : Prop :=
  b ≠ 0 ∧ Int.gcd a b = 1

end Int

namespace Nat

/-- A natural number `n` is composite when `n > 1` and `n` is not prime. So `0` and `1` are not
composite (the sources reserve the word for positive integers and declare `1` neither prime nor
composite).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.1, unnumbered
('Primes and composites').
See more: Stein, Elementary Number Theory, §1.1, Definition 1.1.3 (Prime and Composite).
Catalogue: nt-def-composite-number. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime

/-- One pass of the sieve of Eratosthenes with bound `n` at the index `k`. The array `A[2..n]` is
recorded as the finite set `A` of indices whose entry is still `1`. If `A[k] = 1`, every multiple
`i = 2k, 3k, …, ⌊n / k⌋ k` of `k` up to `n` is marked `0` (removed); otherwise `A` is unchanged.
The body follows Shoup's array (§5.4, p. 115).
Differs from Stein's Algorithm 1.2.3 (p. 12), which starts from P = [2] and the
odd integers from 3 to n, and keeps no array but a list `X` of odd integers and a separate
list `P` of the primes found. Its Step 3 removes from `X` every element divisible by `p`, with
`p` the first element of `X`, already appended to `P`: so `p` itself leaves `X`. When `k ∈ A`,
`Nat.eratosthenesStep` removes `2k, 3k, …, ⌊n / k⌋ k` and leaves `k` in `A`; otherwise it
removes nothing. Stein's algorithm stops when `p > √n` (its Step 2).
The difference is not only one of form: at `n = 1` the value of `Nat.eratosthenesSieve`, which
iterates `Nat.eratosthenesStep`, is `∅` while Stein's Step 1 already holds 2 (`P = [2]`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §5.4, unnumbered
(pseudocode).
See more: Stein, Elementary Number Theory, §1.2, Algorithm 1.2.3.
Catalogue: nt-con-sieve-of-eratosthenes. -/
def eratosthenesStep (n : ℕ) (A : Finset ℕ) (k : ℕ) : Finset ℕ :=
  if k ∈ A then A \ (Finset.Icc 2 (n / k)).image (· * k) else A

/-- The sieve of Eratosthenes with bound `n`: start from the array `A[2..n]` with every entry `1`
(the set `{2, …, n}`), run `Nat.eratosthenesStep n` for `k = 2, 3, …, ⌊√n⌋` in increasing order
(`Nat.sqrt n` is `⌊√n⌋`; for `n < 4` the loop is empty), and return the set of indices whose entry
is still `1`. The source asserts that this is the set of primes `p ≤ n`.
The body follows Shoup's array (§5.4, p. 115).
Differs from Stein's Algorithm 1.2.3 (p. 12), whose Step 1 sets `P = [2]` and `X` to the list
of odd integers from 3 to `n`. At each round Stein takes the first element `p` of `X`; if
`p > √n`, `X` is appended to `P` and the algorithm ends; otherwise `p` is appended to `P` and
every element of `X` divisible by `p`, `p` included, leaves `X`. `Nat.eratosthenesSieve` starts
from `{2, …, n}`, even numbers included, keeps one set, runs the pass at every
`k = 2, …, ⌊√n⌋`, and the pass at `k` does not remove `k`.
The difference is not only one of form: at `n = 1` the value of `Nat.eratosthenesSieve` is `∅`
while Stein's Step 1 already holds 2 (`P = [2]`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §5.4, unnumbered
(pseudocode).
See more: Stein, Elementary Number Theory, §1.2, Algorithm 1.2.3.
Catalogue: nt-con-sieve-of-eratosthenes. -/
def eratosthenesSieve (n : ℕ) : Finset ℕ :=
  (List.range' 2 (Nat.sqrt n - 1)).foldl (eratosthenesStep n) (Finset.Icc 2 n)

end Nat
