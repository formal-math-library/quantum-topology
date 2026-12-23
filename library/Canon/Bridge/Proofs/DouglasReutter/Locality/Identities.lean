/-
The local identities of the three bistellar moves.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Move
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.DouglasReutter.Locality.FromIdentities
import Canon.Lemmas.DouglasReutter.Moves.Balance
import Canon.Lemmas.DouglasReutter.Moves.ThreeThree
import Canon.Lemmas.DouglasReutter.Moves.TwoFour
import Canon.Lemmas.DouglasReutter.Pentagon.LongSideFactorisation

/-!
# The local identities hold

The identity of the (3,3) move (Lemma 4.3.4 of Douglas and Reutter), and from it by the
cancellation (Proposition 4.3.10) that of the (2,4) move (Lemma 4.3.5) and by the balance at a
new vertex that of the (1,5) move (Lemma 4.3.6).

* `DouglasReutter.Locality.hasLocalIdentities`: the three local identities.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

include h in
/-- **The three local identities hold** in a spherical prefusion 2-category over an algebraically
closed field of characteristic zero. -/
theorem hasLocalIdentities (hS : S.IsSpherical) : HasLocalIdentities h S :=
  have hc : Moves.IsCancelling h S := Moves.isCancelling h S
  have h24 : Moves.IdentityTwoFour h S :=
    Moves.identityTwoFour_of h S (Moves.identityThreeThree h S) hc
  { threeThree := isLocalIdentity_of_identityThreeThree h S (Moves.identityThreeThree h S)
    twoFour := isLocalIdentity_of_identityTwoFour h S h24
    oneFive := isLocalIdentity_of_identityOneFive h S
      (Moves.identityOneFive_of h S (h.bicategoryDim_ne_zero P) h24 hc
        (Moves.isBalanced_of h S hS)) }

end DouglasReutter.Locality
