import Canon.Jacobi.FullOpenAlgebra
import Canon.Jacobi.WheelDiagram
import Canon.RingTheory.GradedCompletionExp
import Canon.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.Jacobi.FullOpenAlgebra

/-!
# The wheels element among all open Jacobi diagrams

The wheel with `n` spokes is the open Jacobi diagram made of `n` trivalent vertices joined in a
circle, each of which carries a leg; it has degree `n`. The wheels element of Bar-Natan, Le and
Thurston is the exponential, for the disjoint union, of the series of the wheels with an even
number of spokes, with the modified Bernoulli numbers as coefficients. It is an element of the
completed algebra `B` of all open Jacobi diagrams.

## Main definitions

* `Jacobi.FullOpenSpace.wheel k n`: the wheel with `n` spokes as an open diagram.
* `Jacobi.FullOpenSpace.wheelSeries k`: the series of the wheels under the exponential.
* `Jacobi.FullOpenSpace.wheels k`: the wheels element `Ω`.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion

/-- The wheel with `n` spokes as an open diagram: `n` trivalent vertices joined in a circle, each
of which carries a leg. -/
def wheel (k : Type*) [CommRing k] (n : ℕ) : FullOpenSpace k := of k n n (wheelGraph n)

/-- The wheel with `n` spokes has `2 n` vertices, so its degree is `n`. -/
theorem wheel_mem_degreePart (k : Type*) [CommRing k] (n : ℕ) : wheel k n ∈ degreePart k n :=
  of_mem_degreePart (by omega) (wheelGraph n)

variable (k : Type*) [Field k] [CharZero k]

/-- The series `∑ b_m ω_m` of the wheels `ω_m` with `m` spokes, with the modified Bernoulli
numbers as coefficients; `b_m` vanishes for `m = 0` and for odd `m`, so this is the series of the
`b_{2n} ω_{2n}` with `n ≥ 1`. The wheel `ω_m` has degree `m`. -/
def wheelSeries : Completed k :=
  ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
    rw [PowerSeries.coeff_mk]
    exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩

/-- The **wheels element** `Ω = exp (∑_{n ≥ 1} b_{2n} ω_{2n})` of the completed algebra `B` of
open Jacobi diagrams over a field `k` of characteristic zero: `b_{2n}` are the modified Bernoulli
numbers, `ω_{2n}` is the wheel with `2n` spokes, and the powers and the exponential are taken for
the product of `B`, the disjoint union of diagrams.

See more: bar-natan-le-thurston-wheels p.4
See more: bar-natan-le-thurston-wheels p.5
Convention: the series under the exponential has the term b_m ω_m in each degree m, the degree of the wheel ω_m; b_0 and the b_m with m odd are zero, so it is the series of the b_2n ω_2n with n ≥ 1. The algebra is that of all open diagrams, components without legs allowed. -/
def wheels : Completed k := GradedCompletion.exp (wheelSeries k)

end FullOpenSpace

end Jacobi

end
