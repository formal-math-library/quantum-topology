/-
The inclusion of a braid group into the braid group on one more strand.
-/
import Canon.Braid.Stabilisation

/-!
# The standard inclusion of braid groups

A braid on `n` strands becomes a braid on `n + 1` strands when a straight strand is put to the
right of all the others.

## Main definitions

* `Export.strandInclusion n`: the homomorphism `B_n →* B_{n+1}`.
-/

namespace Export

open Braid

/-- The standard inclusion `ι : B_n → B_{n+1}` of Artin's braid groups: the homomorphism that
sends each generator `σ i` to the generator with the same index, so that a braid is read beside
one straight strand in the last position.

See more: cdm-vassiliev-book p.361
See more: birman-brendle-braids-survey p.5
Convention: the added strand is the last one, on the right; generators are numbered from 0 and keep their index. -/
def strandInclusion (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  BraidGroup.inclSucc n

end Export
