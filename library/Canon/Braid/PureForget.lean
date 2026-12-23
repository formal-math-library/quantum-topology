import Canon.Lemmas.Braid.PureStabilisation

/-!
# Adding a strand to a pure braid

A pure braid on `n` strands becomes a pure braid on `n + 1` strands when one straight strand is
added after the last strand.

## Main definitions

* `Braid.PureBraidGroup.inclSucc n`: the inclusion of `P_n` into `P_{n+1}`.
-/

namespace Braid

namespace PureBraidGroup

/-- The inclusion of the pure braid group on `n` strands into the pure braid group on `n + 1`
strands that adds one straight strand after the last strand: the restriction of
`BraidGroup.inclSucc n` to pure braids, whose values are pure braids again.

See more: cdm-vassiliev-book p.361
See more: birman-brendle-braids-survey p.5
Convention: the new strand is the last one, the rightmost strand of the sources. -/
def inclSucc (n : ℕ) : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1)) :=
  ((BraidGroup.inclSucc n).comp (PureBraidGroup n).subtype).codRestrict (PureBraidGroup (n + 1))
    fun x => inclSucc_mem x.2

end PureBraidGroup

end Braid
