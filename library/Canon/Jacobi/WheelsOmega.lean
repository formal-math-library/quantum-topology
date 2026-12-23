import Canon.Jacobi.Algebra
import Canon.Jacobi.WheelDiagram
import Canon.NumberTheory.ModifiedBernoulli
import Canon.RingTheory.GradedCompletionExp

/-!
# The wheels element as the exponential of the series of the even wheels

The wheels element `Ω` of the completed algebra of open Jacobi diagrams, written as in the
sources: the exponential of the sum over `n ≥ 1` of the wheels with `2 n` spokes, weighted by the
modified Bernoulli numbers.
-/

namespace Jacobi

/-- The wheels element `Ω = exp (∑_{n ≥ 1} b_{2n} ω_{2n})` of the algebra `B` of open Jacobi
diagrams over a field `k` of characteristic zero, an element of the completion of `B` with
respect to the degree. Here `b_{2n}` is the modified Bernoulli number, the coefficient of
`x ^ (2 n)` in `(1 / 2) log (sinh (x / 2) / (x / 2))`, and `ω_{2n}` is the wheel with `2 n`
spokes, of degree `2 n`: the series under the exponential has the term `b_d ω_d` in each even
degree `d ≥ 2` and no other term. The exponential is taken for the product of `B`, the disjoint
union of diagrams, extended to the completion.

See more: bar-natan-le-thurston-wheels p.4
See more: bar-natan-le-thurston-wheels p.5
See more: cdm-vassiliev-book p.326 -/
noncomputable def wheelsOmega (k : Type*) [Field k] [CharZero k] :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.exp
    ⟨PowerSeries.mk fun d =>
      if Even d ∧ 0 < d then algebraMap ℚ k (modifiedBernoulli d) • wheel k d else 0, fun d => by
      rw [PowerSeries.coeff_mk]
      split_ifs
      · exact Submodule.smul_mem _ _ (wheel_mem_degreePart k d)
      · exact Submodule.zero_mem _⟩

end Jacobi
