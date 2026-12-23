import Canon.Hecke.MarkovTrace

/-!
# Markov traces with a given parameter on the last generator

## Main definition

* `HeckeAlgebraB.IsMarkovTraceWithParameter q z tr`: `tr` is a Markov trace with
  `tr (x * g_n) = z * tr x`.
-/

namespace HeckeAlgebraB

variable {k : Type*} [Field k]

/-- The functional `tr` on the limit of the Hecke tower with parameter `q` is the *Markov trace
with parameter `z`*: it is a Markov trace, `tr 1 = 1` and `tr (x * y) = tr (y * x)`, and
inserting the last generator multiplies it by `z`: `tr (x * g) = z * tr x` whenever `x` comes
from the algebra on `n + 1` strands and `g` is the last generator on `n + 2` strands.

See more: birman-brendle-braids-survey p.48
See more: andersen-ueno-rt-from-cft p.15
Convention: `z` is the factor for the generator `g`; the source's factor `η` for the idempotent `e = (q - g) / (1 + q)` is then `(q - z) / (1 + q)`. -/
def IsMarkovTraceWithParameter (q z : k) (tr : Limit k (q - 1) q →ₗ[k] k) : Prop :=
  IsMarkovTrace q tr ∧ ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
    tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n))) =
      z * tr (toLimit (q - 1) q (n + 1) x)

end HeckeAlgebraB
