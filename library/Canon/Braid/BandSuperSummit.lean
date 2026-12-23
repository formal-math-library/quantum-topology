import Canon.Braid.Band
import Canon.Garside.Basic

/-!
# The super summit set of a braid

Every braid `X` on `n` strands has an infimum and a supremum with respect to the band generators
and the element `δ`: the greatest power of `δ` below `X` and the least power of `δ` above `X`.
Within a conjugacy class the infimum is bounded above and the supremum is bounded below, so the
class has a greatest infimum and a least supremum. The super summit set of a braid `W` is made
of the conjugates of `W` that attain both at once. It is a finite, nonempty set, and an
invariant of the conjugacy class; Birman, Ko and Lee use it to solve the conjugacy problem.

## Main definitions

* `BraidGroup.superSummitSet W`: the super summit set of the braid `W`, for the band generators.

It is the set `Garside.superSummitSet` of `Canon.Garside.Basic` taken for the band generators and
the element `δ`.
-/

namespace BraidGroup

open Braid

variable {n : ℕ}

/-- The super summit set of the braid `W` on `n` strands, for the band generators and the
element `δ`: the set of all conjugates `X` of `W` whose infimum is the greatest and whose
supremum is the least among the conjugates of `W`. So with `m` the maximum of `inf Y` and `M`
the minimum of `sup Y` over the conjugates `Y` of `W`, it is the set of conjugates `X` with
`inf X = m` and `sup X = M`.

See more: birman-brendle-braids-survey p.65
Convention: strands are numbered from 0; the infimum and the supremum are taken in their left-divisor form, which for the band generators and `δ` is the same as the form with factors on both sides; for `n ≤ 1` the braid group is trivial and the set is `{1}`. -/
def superSummitSet (W : Braid.BraidGroup n) : Set (Braid.BraidGroup n) :=
  {X | IsConj W X ∧
    (∀ Y, IsConj W Y →
      Garside.inf (bandGenerators n) (dualGarside n) Y ≤
        Garside.inf (bandGenerators n) (dualGarside n) X) ∧
    ∀ Y, IsConj W Y →
      Garside.sup (bandGenerators n) (dualGarside n) X ≤
        Garside.sup (bandGenerators n) (dualGarside n) Y}

end BraidGroup
