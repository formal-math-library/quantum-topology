import Canon.Algebra.Group.Abelian.Elementary
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.GroupTheory.Exponent
import Mathlib.Probability.Distributions.Uniform
import Mathlib.RingTheory.Ideal.Maps

namespace Nat

/-- One run of the splitting algorithm for `n = pq`, `p ≡ q ≡ 3 (mod 4)`, on the random choice
`α ∈ Z⁺_n`, given a multiple `f = t · 2^h` (`t` odd) of `p − 1` and `q − 1`. Set
`d := gcd(rep(α), n)`. If `d ≠ 1`, output `d`. Otherwise set `β := α^t` and
`d' := gcd(rep(β) + 1, n)`. If `d' ∉ {1, n}`, output `d'`. Otherwise output ⸢failure⸣ (`none`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.4, unnumbered,
algorithm box.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
def splitThreeModFourStep (n f : ℕ) (α : ZMod n) : Option ℕ :=
  let d := Nat.gcd α.val n
  if d ≠ 1 then some d
  else
    let d' := Nat.gcd ((α ^ Nat.divMaxPow f 2).val + 1) n
    if d' ≠ 1 ∧ d' ≠ n then some d' else none

/-- The splitting algorithm for `n = pq`, `p ≡ q ≡ 3 (mod 4)`, given `f`. It draws `α` uniformly
from `Z⁺_n`, the non-zero residues modulo `n`, and runs `Nat.splitThreeModFourStep n f α`. The
value is the output distribution on `Option ℕ`, where `none` is ⸢failure⸣. The set `Z⁺_n` is
non-empty exactly when `n > 1`, which the definition requires.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.4, unnumbered,
algorithm box.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
noncomputable def splitThreeModFour (n f : ℕ) [NeZero n] (hn : 1 < n) : PMF (Option ℕ) :=
  haveI : Fact (1 < n) := ⟨hn⟩
  (PMF.uniformOfFinset ((Finset.univ : Finset (ZMod n)).filter (· ≠ 0))
    (Finset.filter_nonempty_iff.2 ⟨1, Finset.mem_univ _, one_ne_zero⟩)).map
      (splitThreeModFourStep n f)

open Classical in
/-- The splitting step of the factoring reduction, applied to a number `n` that the primality test
has declared composite, given `f`. An even `n` is split off as `2`. A perfect power
`n = a^b` (`a, b ≥ 2`) is split off as its least such base `a`. Any other `n` (odd and not a
perfect power) is passed to the probabilistic splitting algorithm `gen n f`. The output
distribution is on `Option ℕ`, where `none` is ⸢failure⸣.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.4, unnumbered,
prose.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
noncomputable def splitComposite (gen : ℕ → ℕ → PMF (Option ℕ)) (f n : ℕ) : PMF (Option ℕ) :=
  if 2 ∣ n then PMF.pure (some 2)
  else if h : ∃ a, 2 ≤ a ∧ ∃ b, 2 ≤ b ∧ a ^ b = n then PMF.pure (some (Nat.find h))
  else gen n f

/-- The recursive reduction of factoring to splitting, given `f` (a non-zero multiple of `λ(n)` in
the source). The parameters are a primality test `test` (Miller–Rabin in the source), which may
err, and the probabilistic splitting algorithm `gen` for the odd non-perfect-power case. On `n = 1`
it halts with the empty factorization. Otherwise it runs `test n` and halts with `{n}` if `n` is
declared prime. Otherwise it splits `n = d · (n / d)` by `Nat.splitComposite gen f n` and factors
both parts recursively and independently, reusing the same `f`. The output is a multiset of
factors, or ⸢failure⸣ (`none`) if a split fails or is not a proper divisor `1 < d < n`. Failure
is also the output on `n = 0`, which has no factorization.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.4, unnumbered,
prose.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
noncomputable def factorBySplitting (test : ℕ → PMF Bool) (gen : ℕ → ℕ → PMF (Option ℕ))
    (f : ℕ) : ℕ → PMF (Option (Multiset ℕ))
  | n =>
    if n = 0 then PMF.pure none
    else if n = 1 then PMF.pure (some 0)
    else (test n).bind fun isPrime =>
      if isPrime then PMF.pure (some {n})
      else (splitComposite gen f n).bind fun
        | some d =>
          if h : 1 < d ∧ d < n ∧ d ∣ n then
            (factorBySplitting test gen f d).bind fun r₁ =>
              (factorBySplitting test gen f (n / d)).map fun r₂ =>
                r₁.bind fun m₁ => r₂.map (m₁ + ·)
          else PMF.pure none
        | none => PMF.pure none
termination_by n => n
decreasing_by
  · exact h.2.1
  · exact Nat.div_lt_self (by have := h.2.1; omega) h.1

end Nat
