import Canon.Lemmas.BraidRep.SmallRank.Mirror

/-!
# The mirror automorphism of the braid group

## Main definitions

* `RefAgreement.Braid.mirrorAut`: the automorphism of the presented braid group that inverts
  every generator.
-/

noncomputable section

namespace RefAgreement.Braid

/-- The mirror automorphism of the presented braid group: each generator `σ i` goes to its
inverse, and it is its own inverse.

See more: standard textbooks -/
def mirrorAut (n : ℕ) : MulAut (_root_.Braid.BraidGroup n) :=
  MonoidHom.toMulEquiv (_root_.Braid.BraidGroup.mirror n) (_root_.Braid.BraidGroup.mirror n)
    (MonoidHom.ext _root_.Braid.BraidGroup.mirror_mirror)
    (MonoidHom.ext _root_.Braid.BraidGroup.mirror_mirror)

end RefAgreement.Braid
