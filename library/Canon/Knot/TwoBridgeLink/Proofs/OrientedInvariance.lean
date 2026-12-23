/-
The fraction of an oriented two-bridge link is an invariant: proof.
-/
import Canon.Bridge.Proofs.Knot.OrientedPlatCover
import Canon.Bridge.Proofs.Knot.OrientedPlatPosition
import Canon.Knot.TwoBridgeLink.Statements

/-!
# The fraction of an oriented two-bridge link is an invariant: proof

`Knot.eq_and_modEq_of_isSchubertTwoBridge_proved`.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- If for odd `q`, `q'` Schubert's oriented links `b(p, q)` and `b(p', q')` are equivalent as
oriented links, components permutable, then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `2p`.

Route: by lens spaces as double branched coverings, also for the directions, in place of Schubert's
comparison of normal forms (`TwoBridgeCover.eq_and_modEq_two_mul_of_crossesLikePlat`).  Each link is
carried by an orientation-preserving homeomorphism onto the plat of a twist word, where it crosses
the equator with both upper chords run alike
(`TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge`); over the plat lies a lens space as
double branched covering (`TwoBridgeCover.exists_cover_twistWord`); the equivalence lifts to a map
of degree one, and the classification of lens spaces (`Manifold3.LensClassification.modEq_of_lift`)
gives the congruence modulo `p` (`TwoBridgeCover.exists_lift`); the rule of crossing directs the
great circles over the components (`TwoBridgeCover.IsPlatCover.exists_directed_param`), and the lift
keeps their linking sign, which refines the congruence to one modulo `2p`
(`TwoBridgeCover.modEq_two_mul_of_isPlatCover`). -/
theorem eq_and_modEq_of_isSchubertTwoBridge_proved {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hK : IsSchubertTwoBridge p q K) (hK' : IsSchubertTwoBridge p' q' K')
    (h : OrientedLinkEquivalent K K') :
    p = p' ∧ (q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p]) := by
  obtain ⟨l, g, hl, hg, hgi, hgK, -⟩ :=
    TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge hK
  obtain ⟨l', g', hl', hg', hgi', hgK', -⟩ :=
    TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge hK'
  exact TwoBridgeCover.eq_and_modEq_two_mul_of_crossesLikePlat hp hp' hq hq' hl hl' hg hg' hgi hgi'
    hgK hgK' h

end Knot
