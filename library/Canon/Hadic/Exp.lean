/-
Exponentials and q-exponentials in algebras over a power series ring.
-/
import Canon.Hadic.Convergent
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exponential and `q`-exponential series in the `h`-adic topology

Let `k` be a commutative ring, `h = X` the variable of the power series ring `k⟦X⟧`, and `A` an
algebra over `k⟦X⟧`.  When `A` is separated and complete for the `h`-adic topology and `x` is a
multiple of `h`, the powers `x ^ m` tend to `0`, so every series `∑ cₘ x ^ m` with coefficients
in `k⟦X⟧` has a sum.  This file gives the two series of this kind that occur in the universal
R-matrix of a quantum group.

## Main definitions

* `Hadic.exp k x`: the exponential `∑ x ^ m / m!`, over a `ℚ`-algebra `k`.
* `Hadic.qExp k p x`: the `q`-exponential `∑ x ^ m / (m)_p!` at the base `p`, where
  `(m)_p! = ∏_{j=1}^{m} (1 + p + ⋯ + p^(j-1))` is inverted in `A`; its terms are
  `Hadic.qExpTerm k p x m`.  A series with finitely many terms other than `0`, as for a nilpotent
  `x`, is summed without any topology.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The exponential `exp x = ∑_{m ≥ 0} x ^ m / m!` of an element `x` of an algebra `A` over the
power series ring `k⟦X⟧`, for a `ℚ`-algebra `k`: the sum of this series in the `h`-adic
topology of `A`, `h = X`.  The series converges when `A` is complete and `x` is a multiple of
`h`, as in the Cartan part `exp (h • ∑ cᵢⱼ Hᵢ ⊗ Hⱼ)` of a universal R-matrix.

See more: lyubashenko-invariants-mcg p.22
See more: habiro-le-unified-simple-lie p.43
Convention: the value is that of `Hadic.tsum`: the finite sum if only finitely many terms are not `0`, as for a nilpotent `x`; otherwise the sum of the series if it has exactly one, as a convergent series in a separated `A` has, and `0` if not. -/
noncomputable def exp [Algebra ℚ k] (x : A) : A :=
  tsum k fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) • x ^ m

/-- The term of index `m` of the `q`-exponential series at the base `p`: the power `x ^ m`
divided by the number `(m)_p! = ∏_{j=1}^{m} (1 + p + ⋯ + p^(j-1))`, that is, multiplied by the
inverse of the image of `(m)_p!` in the algebra `A`; the term is `0` when that image is not
invertible. -/
noncomputable def qExpTerm (p : k⟦X⟧) (x : A) (m : ℕ) : A :=
  Ring.inverse
      (algebraMap k⟦X⟧ A (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) *
    x ^ m

open Classical in
/-- The `q`-exponential `exp_p x = ∑_{m ≥ 0} x ^ m / (m)_p!` at the base `p`, a power series in
`k⟦X⟧`, of an element `x` of an algebra `A` over `k⟦X⟧`, as it enters the universal R-matrix of
an `h`-adic quantum group.  Here `(m)_p! = (1)_p (2)_p ⋯ (m)_p` and
`(j)_p = 1 + p + ⋯ + p^(j-1)`, which is `(p^j - 1) / (p - 1)` when `p - 1` is invertible, and
the division by `(m)_p!` is the multiplication by the inverse of its image in `A`.  When only
finitely many terms of the series are not `0`, as for a nilpotent `x`, the value is their sum;
otherwise it is the sum of the series in the `h`-adic topology of `A`, which exists when `A` is
complete and `x` is a multiple of `h`.  At `p = 1` this is the exponential series.

See more: lyubashenko-invariants-mcg p.22
See more: lyubashenko-invariants-mcg p.4
Convention: a term whose `(m)_p!` is not invertible in `A` is `0`; a series with infinitely many terms is summed by `Hadic.tsum`: the value is its sum if it has exactly one, as a convergent series in a separated `A` has, and `0` otherwise. -/
noncomputable def qExp (p : k⟦X⟧) (x : A) : A :=
  if (Function.support (qExpTerm k p x)).Finite then ∑ᶠ m, qExpTerm k p x m
  else tsum k (qExpTerm k p x)

end Hadic
