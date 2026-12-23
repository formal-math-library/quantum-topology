import Canon.Braid.Basic
import Canon.Braid.PlaneConfiguration

/-!
# Isomorphisms that realise the generators by half twists

## Main definitions

* `RefAgreement.Braid.IsHalfTwistIso e`: the isomorphism `e` from the presented to the
  configuration braid group sends each generator to the class of its half twist.
-/

namespace RefAgreement.Braid

/-- An isomorphism `e` of the presented braid group on `n` strands onto the fundamental group of
the unordered configurations of `n` points of the plane sends each generator `σ j` to the class
`Braid.halfTwistClass j` of the counterclockwise half twist of the `j`-th and the next point.

See more: standard textbooks -/
def IsHalfTwistIso {n : ℕ} (e : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n) :
    Prop :=
  ∀ j : Fin (n - 1), e (_root_.Braid.BraidGroup.σ j) = _root_.Braid.halfTwistClass j

end RefAgreement.Braid
