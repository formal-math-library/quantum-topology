import Canon.Garside.SuperSummitInvariance.Statements
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# Proof that the super summit set is an invariant of the conjugacy class

The super summit set of a braid is cut out of its conjugacy class by conditions that mention
only that class, and conjugate braids have the same conjugacy class.
-/

namespace Braid

set_option linter.unusedVariables false in
/-- Conjugate braids have the same super summit set for the band generators and `δ_n`.

Route: Birman, Ko and Lee state this without proof, as evident from the definition; no result is
cited. The argument here is `Garside.superSummitSet_eq_of_isConj`: a member of the super summit
set of `W` is a conjugate of `W` whose infimum is the greatest and whose supremum is the least
among the conjugates of `W`, and since conjugacy is an equivalence relation
(`IsConj.trans`, `IsConj.symm`) the conjugates of `W'` are exactly the conjugates of `W`, so
both conditions read the same for `W'`. The hypothesis `1 ≤ n` of the statement is not used, and
nothing about the band generators or the element `δ` is needed: the equality holds for any
generating set and any element of any group. -/
theorem superSummitSet_eq_of_isConj_proved (n : ℕ) (hn : 1 ≤ n) (W W' : BraidGroup n)
    (h : IsConj W W') :
    Garside.superSummitSet (bandGenerators n) (dualGarside n) W' =
      Garside.superSummitSet (bandGenerators n) (dualGarside n) W :=
  Garside.superSummitSet_eq_of_isConj (bandGenerators n) (dualGarside n) h

end Braid
