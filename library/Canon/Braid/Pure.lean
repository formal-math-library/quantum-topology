import Canon.Braid.Perm

/-!
# Pure braid groups

A braid is pure when every strand ends at the place where it started, that is, when its
permutation is trivial. The pure braids on `n` strands form a normal subgroup of the braid group.

## Main definitions

* `Braid.PureBraidGroup n`: the subgroup of pure braids of `Braid.BraidGroup n`.
* `Braid.PureBraidGroup.A s t`: the pure braid in which the strands `s` and `t` make one full
  twist around each other, the square of the source's band generator `σ_{s,t}`.

The first lemmas on both are in `Canon.Lemmas.Braid.Pure`.
-/

namespace Braid

/-- The pure braid group `P_n` on `n` strands: the subgroup of the braid group `B_n` formed by
the braids with trivial permutation, that is, the kernel of `BraidGroup.toPerm n`.

See more: cdm-vassiliev-book p.30
See more: birman-brendle-braids-survey p.4 -/
def PureBraidGroup (n : ℕ) : Subgroup (BraidGroup n) :=
  (BraidGroup.toPerm n).ker

namespace PureBraidGroup

instance instNormal (n : ℕ) : (PureBraidGroup n).Normal :=
  MonoidHom.normal_ker _

/-- The list `σ 0, σ 1, …, σ (n - 2)` of the Artin generators of the braid group on `n`
strands, in increasing order. -/
def generators (n : ℕ) : List (BraidGroup n) :=
  (List.finRange (n - 1)).map BraidGroup.σ

/-- The pure braid `A s t` on `n` strands, for two strands `s` and `t`. For `s < t` it is
`(σ (t - 1) * ⋯ * σ (s + 1)) * σ s ^ 2 * (σ (t - 1) * ⋯ * σ (s + 1))⁻¹`, the square of the
source's band generator `σ_{s,t}`: the strands `s` and `t` make one full twist around each
other.  And `A t s = A s t`.

See more: birman-brendle-braids-survey p.5
Convention: strands are numbered from 0, so `A s t` is the source's A_{s+1,t+1}; on the diagonal, where the source defines nothing, `A s s = 1`. -/
def A {n : ℕ} (s t : Fin n) : BraidGroup n :=
  if s = t then 1
  else
    let u := (((generators n).take (max s.val t.val)).drop (min s.val t.val + 1)).reverse.prod
    u * (generators n).getD (min s.val t.val) 1 ^ 2 * u⁻¹

end PureBraidGroup

end Braid
