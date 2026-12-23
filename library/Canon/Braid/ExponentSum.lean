import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# The exponent sum of a braid

The homomorphism from the braid group to the integers that sends every Artin generator to the
integer `1`. On the braid of a word it is the sum of the exponents of the letters of the word.

## Main definitions

* `Braid.BraidGroup.exponentSum n`: the homomorphism `B_n →* Multiplicative ℤ`.
-/

namespace Braid

namespace BraidGroup

/-- The exponent sum of a braid: the homomorphism from the braid group on `n` strands to the
integers, written multiplicatively, that sends every generator `σ i` to the integer `1`, that is,
to `Multiplicative.ofAdd 1`. Its value on the braid of a word is the number of letters that are
generators minus the number of letters that are inverses of generators.

See more: birman-brendle-braids-survey p.65
Convention: the target is `Multiplicative ℤ`, so that the map is a homomorphism of groups; the integer is `Multiplicative.toAdd (exponentSum n β)`. -/
def exponentSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => mul_comm _ _) (fun _ _ _ => rfl)

end BraidGroup

end Braid
