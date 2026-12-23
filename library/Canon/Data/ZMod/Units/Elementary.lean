import Canon.Data.ZMod.Elementary
import Mathlib.Data.Nat.Totient

namespace ZMod

/-- Shoup's addition algorithm in `ℤ_n` on canonical representatives: given `rep(α) = a` and
`rep(β) = b` in `{0, …, n − 1}`, form the integer sum `a + b` and subtract `n` if the result is
`≥ n`. The output is `rep(α + β)`. Inputs outside `{0, …, n − 1}` are outside the source; the
function is total, `n` is subtracted at most once (so the value is `≥ n` when `a + b ≥ 2n`), and
for `n = 0` it returns `a + b`. Not claimed: that the value is `< n` or is `(a + b) % n` (true for
`a, b < n`, a statement), and the source's running time `O(len(n))`. Regime: the source assumes
`n > 0` and operands `a = rep(α)`, `b = rep(β)` in `{0, …, n − 1}`; here `n`, `a`, `b` are any
natural numbers; recovered by restricting to `n > 0` and `a, b < n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered, p. 65.
Catalogue: nt-con-basic-arithmetic-algorithms-in-zn. -/
def addVal (n a b : ℕ) : ℕ :=
  if n ≤ a + b then a + b - n else a + b

/-- Shoup's subtraction algorithm in `ℤ_n` on canonical representatives: given `rep(α) = a` and
`rep(β) = b` in `{0, …, n − 1}`, form the integer difference `a − b` and add `n` if it is
negative. The difference is negative exactly when `a < b`, and then, for `b ≤ a + n` (so for
every `b < n`), `a − b + n = a + n − b`, which is what is computed in `ℕ`. The output is
`rep(α − β)`. Inputs outside `{0, …, n − 1}` are outside the source; the function is total: for
`b > a + n` the subtraction in `ℕ` truncates and the value is `0`, for `a ≥ b` nothing is reduced,
and for `n = 0` it returns the truncated difference `a - b`. Not claimed: that the value is `< n`
or is a remainder modulo `n` (true for `a, b < n`, a statement), and the source's running time
`O(len(n))`. Regime: the source assumes `n > 0` and operands `a = rep(α)`, `b = rep(β)` in
`{0, …, n − 1}`; here `n`, `a`, `b` are any natural numbers; recovered by restricting to `n > 0`
and `a, b < n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered, p. 65.
Catalogue: nt-con-basic-arithmetic-algorithms-in-zn. -/
def subVal (n a b : ℕ) : ℕ :=
  if a < b then a + n - b else a - b

/-- Shoup's multiplication algorithm in `ℤ_n` on canonical representatives. Given `rep(α) = a` and
`rep(β) = b`, form the integer product `ab` and take its remainder on division by `n`. The output
is `rep(αβ)`. The function is total: for `n > 0` the value is `< n` whatever `a` and `b` are, and
for `n = 0` it returns `ab` (`Nat.mod_zero`). Not claimed: the source's running time
`O(len(n)^2)`, nor its further cost count.
Regime: the source assumes `n > 0` and operands `a = rep(α)`, `b = rep(β)` in `{0, …, n − 1}`;
here `n`, `a`, `b` are any natural numbers; recovered by restricting to `n > 0` and `a, b < n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered, p. 65.
Catalogue: nt-con-basic-arithmetic-algorithms-in-zn. -/
def mulVal (n a b : ℕ) : ℕ :=
  a * b % n

/-- Shoup's inverse in `ℤ_p` via Fermat's little theorem: the power `a ^ (p − 2)` of the class `a`
(the source's `α`), computed by `npowBinRec`, the right-to-left repeated squaring. For `p` prime
and `a ≠ 0`, `a ^ (p − 1) = 1` gives `a · a ^ (p − 2) = 1`. The source assumes `p` prime and
`a ∈ ℤ_p^*`; the function is total, the exponent `p − 2` being truncated in `ℕ`: it gives `1` when
`p ≤ 2` (exponent `0`; so `1` at `a = 0`, `p = 2`), `0` at `a = 0` for `p > 2`, and in general no
inverse for composite `p`. Not claimed: that the value is an inverse of `a` (a statement, under
the source's hypotheses), and the source's running time `O(len(p)^3)`. Regime: the source assumes
`p` prime and `α ∈ ℤ_p^*`; here `p` is any natural number and `a` any class of `ZMod p`;
recovered by taking `p` prime and `a ≠ 0`, which in `ZMod p` is `IsUnit a`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered, p. 66.
Catalogue: nt-con-modular-inverse-via-fermat-s-little-theorem. -/
def invFermat (p : ℕ) (a : ZMod p) : ZMod p :=
  npowBinRec (p - 2) a

end ZMod
