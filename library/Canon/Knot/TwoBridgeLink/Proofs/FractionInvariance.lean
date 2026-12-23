/-
The fraction of a two-bridge link is an invariant: proof.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeNecessity
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Bridge.Proofs.Knot.OrientedPlatCover
import Canon.Bridge.Proofs.Knot.OrientedPlatPosition
import Canon.Bridge.Proofs.Knot.OrientedTwoBridgePlats
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency

/-!
# The fraction of a two-bridge link is an invariant: proof

`Knot.eq_and_modEq_of_isTwoBridgeLink_proved`.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- If two two-bridge links are the same unoriented link of the 3-sphere, mirror images not being
identified, then `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p`.

Route: by lens spaces as double branched coverings
(`TwoBridgeCover.eq_and_modEq_of_image_carrier`): the sphere is doubly covered by a lens space
`L(p, m)`, `m q ≡ 1`, branched along the plat of the link
(`TwoBridgeCover.exists_cover_of_fraction`); the coverings of a simply connected space branched
along one link are unique (`BranchedCover.exists_homeomorph_of_simplyConnected`); the lift of an
orientation-preserving homeomorphism has degree one, as the coverings of one `p` are homotopic maps
of non-zero degree after the projection of the sphere (`TwoBridgeCover.exists_lift`); the
classification of lens spaces (`Manifold3.LensClassification.modEq_of_lift`) with the degree then
gives the congruence. -/
theorem eq_and_modEq_of_isTwoBridgeLink_proved {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsTwoBridgeLink p q K) (hK' : IsTwoBridgeLink p' q' K')
    (h : OrientationPreservingEquivalent K.carrier K'.carrier) :
    p = p' ∧ (q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) := by
  obtain ⟨hpq, a, ha, o, hd⟩ := hK
  obtain ⟨hpq', a', ha', o', hd'⟩ := hK'
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq (by exact_mod_cast hp.ne') hpq ha
  obtain ⟨σ', hσ'⟩ := Diagram.exists_units_fraction_eq (by exact_mod_cast hp'.ne') hpq' ha'
  obtain ⟨g, hg, hgi⟩ := h
  exact TwoBridgeCover.eq_and_modEq_of_image_carrier hp hp'
    (by rintro rfl; exact Int.not_odd_zero hq) (by rintro rfl; exact Int.not_odd_zero hq')
    hσ hσ' hd hd' hg hgi

end Knot
