/-
The q-Pochhammer symbol `(q)_n` of Habiro's cyclotomic completion.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The polynomials `(q)_n`

`HabiroRingB.qPochhammer n` is the polynomial `(q)_n = (1 - q)(1 - q²)⋯(1 - qⁿ)` in `ℤ[q]`,
whose principal ideals define the Habiro ring.
-/

namespace HabiroRingB

open Polynomial

/-- The polynomial `(q)_n = (1 - q)(1 - q^2) ⋯ (1 - q^n)` in `ℤ[q]`, the empty product `(q)_0`
being `1`; the indeterminate `q` is `Polynomial.X`.

See more: habiro-unified-wrt p.2 -/
noncomputable def qPochhammer (n : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range n, (1 - X ^ (i + 1))

end HabiroRingB
