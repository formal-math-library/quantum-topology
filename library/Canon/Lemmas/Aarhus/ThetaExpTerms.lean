/-
The terms of the exponentials of multiples of the theta graph.
-/
import Canon.Lemmas.Aarhus.ThetaExp

/-!
# The terms of the series `exp (c θ)`

* `Aarhus.eq_thetaExp_iff`: the term of degree `n` is `cⁿ / n!` times the union of `n` theta graphs,
  and this determines the series.
-/

namespace Aarhus

open Jacobi GradedCompletion

/-- **The exponential series of the theta graph**: `exp (c θ)` is the series whose term of degree
`n` is `cⁿ / n!` times the disjoint union of `n` theta graphs. -/
theorem eq_thetaExp_iff {c : ℂ} {x : Space.Completed ℂ} : x = thetaExp c ↔
    ∀ n, component (Space.degreePart ℂ) n x =
      (c ^ n / (n.factorial : ℂ)) • Diagram.theta.cls ℂ ^ n := by
  refine GradedCompletion.ext_iff.trans (forall_congr' fun n => ?_)
  rw [thetaExp, component_exp_ofHomogeneous_one]
  simp only [smul_pow, smul_smul, div_eq_inv_mul, map_inv₀, map_natCast]

end Aarhus
