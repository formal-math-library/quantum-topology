/-
The intersection form of the torus.
-/
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Prod

/-!
# The intersection form of the torus

On `H₁ = ℤ²` with the basis `A = (1, 0)`, `B = (0, 1)`.
-/

namespace ComplementaryLemmas.BranchedCover

/-- The intersection number `(a, b)·(c, d) = ad - bc`. -/
def torusForm : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.mul.comp (.fst ℤ ℤ)).compl₂ (.snd ℤ ℤ) -
    (AddMonoidHom.mul.comp (.snd ℤ ℤ)).compl₂ (.fst ℤ ℤ)

end ComplementaryLemmas.BranchedCover
