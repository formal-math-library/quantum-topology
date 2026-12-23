import Canon.Braid.ArtinEndomorphism
import Canon.Lemmas.Agreement.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.Basic

/-!
# Artin's representation of the braid group

## Main definitions

* `RefAgreement.Braid.artinRepresentation n`: the action of the presented braid group on the free
  group of rank `n`.
-/

noncomputable section

namespace RefAgreement.Braid

/-- Artin's representation of the presented braid group on `n` strands by automorphisms of the
free group on `x_0, …, x_{n-1}`: the homomorphism that sends the generator `σ i` to the
automorphism `Braid.artinEndomorphism i`, with `x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i`.

See more: shpilrain-representing-braids-automorphisms p.1
Convention: indices count from `0`; automorphisms multiply by composition, the right factor first, so the last letter of a word acts first. -/
def artinRepresentation (n : ℕ) :
    _root_.Braid.BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  _root_.Braid.BraidGroup.lift
    (fun i => MulEquiv.ofBijective (_root_.Braid.artinEndomorphism i)
      (_root_.Braid.artinEndomorphism_bijective i))
    artinEndomorphism_comm artinEndomorphism_braid

end RefAgreement.Braid
