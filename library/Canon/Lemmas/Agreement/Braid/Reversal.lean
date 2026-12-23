import Canon.Lemmas.BraidRep.SmallRank.Mirror
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The reversal of braid words

Artin's relations are unchanged when every product is reversed: the mirror automorphism followed
by inversion is an isomorphism of a braid group onto its opposite group that fixes the generators.
-/

namespace RefAgreement.Braid

open _root_.Braid _root_.Braid.BraidGroup MulOpposite

/-- Reading words backwards: some isomorphism of the braid group onto its opposite group fixes
each generator. -/
theorem exists_σ_op (n : ℕ) :
    ∃ r : _root_.Braid.BraidGroup n ≃* (_root_.Braid.BraidGroup n)ᵐᵒᵖ,
      ∀ i, r (σ i) = op (σ i) :=
  ⟨(MulEquiv.ofBijective (mirror n) (Function.Involutive.bijective mirror_mirror)).trans
      (MulEquiv.inv' _),
    fun i => by simp [mirror_σ i]⟩

end RefAgreement.Braid
