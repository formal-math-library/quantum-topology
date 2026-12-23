/-
Splittings of a group: amalgamated free products and HNN extensions.
-/
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.HNNExtension

/-!
# Splittings of a group over a subgroup

A group `G` *splits over* a subgroup `C` when it can be written, in a way that is not trivial, as
a free product with amalgamation `A *_C B` or as an HNN extension `H *_C`.  Both descriptions are
taken inside `G`: the factors `A`, `B` and the base `H` are subgroups of `G`, the stable letter is
an element of `G`, and the condition is that the canonical homomorphism from Mathlib's
amalgamated product `Monoid.PushoutI`, respectively from Mathlib's `HNNExtension`, to `G` is
bijective.

## Main definitions

* `Group.amalgamHom K`: the canonical homomorphism to `G` from the free product of a family `K` of
  subgroups of `G` amalgamated along their common intersection.
* `Group.SplitsOver C`: the group splits over its subgroup `C`.
-/

namespace Group

variable {G : Type*} [Group G]

/-- The canonical homomorphism to `G` from the free product of the subgroups `K i` of `G`
amalgamated along their common intersection `⨅ i, K i`: on each factor `K i` and on the
amalgamated subgroup it is the inclusion into `G`. -/
def amalgamHom {ι : Type*} (K : ι → Subgroup G) :
    Monoid.PushoutI (fun i => Subgroup.inclusion (iInf_le K i)) →* G :=
  Monoid.PushoutI.lift (fun i => (K i).subtype) (⨅ i, K i).subtype (fun _ => rfl)

/-- The group `G` *splits over* its subgroup `C` if one of the following holds.

* Amalgamated free product: there are two subgroups `K true` and `K false` of `G`, neither of
  them equal to `G`, with intersection `C`, such that `G` is their free product amalgamated
  along `C`; that is, the canonical homomorphism `Group.amalgamHom K` is bijective.
* HNN extension: there are a subgroup `H` of `G`, two subgroups `A` and `B` of `H`, an
  isomorphism `φ : A ≃* B` and an element `t` of `G` with `t a t⁻¹ = φ a` for all `a` in `A`,
  such that `A`, as a subgroup of `G`, is `C`, and such that `G` is the HNN extension of `H`
  along `φ` with stable letter `t`; that is, the homomorphism from Mathlib's
  `HNNExtension H A B φ` to `G` that is the inclusion on `H` and sends the stable letter to `t`
  is bijective.

A group has a nontrivial splitting when it splits over some subgroup.

See more: standard textbooks
Convention: the two factors of an amalgamated product are proper subgroups, which is the usual meaning of a nontrivial amalgam; an HNN extension is never trivial, its base being automatically a proper subgroup. -/
def SplitsOver (C : Subgroup G) : Prop :=
  (∃ K : Bool → Subgroup G, K true ≠ ⊤ ∧ K false ≠ ⊤ ∧ ⨅ i, K i = C ∧
      Function.Bijective (amalgamHom K)) ∨
    ∃ (H : Subgroup G) (A B : Subgroup H) (φ : A ≃* B) (t : G)
      (ht : ∀ a : A, t * H.subtype (a : H) = H.subtype (φ a : H) * t),
      A.map H.subtype = C ∧ Function.Bijective (HNNExtension.lift H.subtype t ht)

end Group
