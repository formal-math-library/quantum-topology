import Canon.Hecke.MarkovTrace
import Mathlib.Data.Complex.Basic

/-!
# The radical of the trace `tr_{N,K}` on a stage of the Hecke tower

For `N ≥ 2`, `K ≥ 1` and `q = exp (2πi / (N + K))` the trace `tr_{N,K}` on the tower of Hecke
algebras is the Markov trace with weight `η_{N,K} = (q - q^N) / ((1 + q) (1 - q^N))`; it is also
the normalised closure of braids in the 3-sphere followed by the framed HOMFLY-PT polynomial.
Its radical on `n` strands is what purification divides out.

## Main definition

* `HeckeAlgebraB.traceRadical q N n`: the elements `x` of the algebra on `n` strands with
  `tr_{N,K} (x y) = 0` for all `y` on `n` strands.
-/

namespace HeckeAlgebraB

/-- The radical `N_n^{N,K}` of the trace `tr_{N,K}` on `n` strands: the elements `x` of the Hecke
algebra on `n` strands with `tr_{N,K} (x * y) = 0` for every `y` on `n` strands.  The trace
`tr_{N,K}` is the Markov trace on the tower whose weight, its value on the first idempotent
generator, is `η_{N,K} = (q - q ^ N) / ((1 + q) (1 - q ^ N))`; for `q ≠ -1` there is exactly one
(`HeckeAlgebraB.existsUnique_isMarkovTrace_weight`), so the quantifier over such traces names
this one trace.

Convention: `q` is the parameter of the tower, `exp(2πi/(K+N))` in the source, through which alone `K` enters; any `q` is allowed, the domain being `q ≠ -1`, `q ^ N ≠ 1`. `tr_{N,K}` is read as `Tr_{N,K}` of weight `η_{N,K}`, which the source proves equal to closure followed by framed Homfly.

See more: andersen-ueno-rt-from-cft p.11; andersen-ueno-rt-from-cft p.12; andersen-ueno-rt-from-cft p.16; andersen-ueno-rt-from-cft p.15 -/
def traceRadical (q : ℂ) (N n : ℕ) : Submodule ℂ (HeckeAlgebraB ℂ (q - 1) q n) where
  carrier := {x | ∀ tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ, IsMarkovTrace q tr →
    tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)) →
      ∀ y, tr (toLimit (q - 1) q n (x * y)) = 0}
  add_mem' {x x'} hx hx' tr h h' y := by
    rw [add_mul, map_add, map_add, hx tr h h' y, hx' tr h h' y, add_zero]
  zero_mem' tr _ _ y := by rw [zero_mul, map_zero, map_zero]
  smul_mem' r x hx tr h h' y := by
    rw [smul_mul_assoc, map_smul, map_smul, hx tr h h' y, smul_zero]

end HeckeAlgebraB
