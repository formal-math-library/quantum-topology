import Canon.Braid.Band
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Words in the band generators

A word in the band generators of the braid group and their inverses represents a braid, the
product of its letters. Such words are the inputs of the algorithms for the word problem and
for the conjugacy problem that work with the band generators.

## Main definitions

* `Braid.bandMk n`: the braid represented by a word in the band generators and their inverses.

The braid represented by a word in the Artin generators is `Braid.BraidGroup.mk`.
-/

namespace Braid

/-- The braid represented by a word in the band generators and their inverses, as a
homomorphism from the free group on the pairs of strands: the one that sends the letter
`(t, s)` to the band generator of the strands `t` and `s`. A word given by its list of letters
`w : List ((Fin n × Fin n) × Bool)`, where the flag `true` marks a generator and `false` the
inverse of one, represents the braid `bandMk n (FreeGroup.mk w)`, the product of its letters
from left to right.

See more: birman-brendle-braids-survey p.60
See more: birman-brendle-braids-survey p.4
Convention: a letter `(t, t)`, outside the source's range, stands for the trivial braid; `(t, s)` and `(s, t)` both stand for `band t s`, the source's σ_{s+1,t+1} = σ_{t+1,s+1} (strands are numbered from 0); a word is taken up to free reduction, as an element of the free group on the pairs of strands. -/
def bandMk (n : ℕ) : FreeGroup (Fin n × Fin n) →* BraidGroup n :=
  FreeGroup.lift (Function.uncurry band)

end Braid
