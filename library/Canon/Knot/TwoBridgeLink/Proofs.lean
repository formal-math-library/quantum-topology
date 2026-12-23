/-
Two-bridge links with congruent fractions are equivalent: proof.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeNecessity
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Lemmas.Diagram.RationalFraction

/-!
# Two-bridge links with congruent fractions are equivalent: proof

`Knot.orientationPreservingEquivalent_of_isTwoBridgeLink_proved`.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- Two-bridge links with `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p` are the same unoriented
link of the 3-sphere.

Route: each link is carried by a homeomorphism isotopic to the identity onto the plat of a twist
word (`TwoBridgeCover.exists_isotopicB_refl_image_carrier_platSet`); plats with congruent
fractions differ by such a homeomorphism, as their gluing maps differ by maps extending over the
balls (`TwoBridgeCover.exists_isotopicB_refl_image_platSet`), in place of Schubert's comparison
of normal forms; a map isotopic to the identity preserves orientation
(`TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl`). -/
theorem orientationPreservingEquivalent_of_isTwoBridgeLink_proved {p p' : ℕ} {q q' : ℤ}
    (hp : 0 < p) (hp' : 0 < p') (hq : Odd q) (hq' : Odd q')
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsTwoBridgeLink p q K) (hK' : IsTwoBridgeLink p' q' K') (h : p = p')
    (hc : q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p]) :
    OrientationPreservingEquivalent K.carrier K'.carrier := by
  subst h
  obtain ⟨hpq, a, ha, o, hd⟩ := hK
  obtain ⟨hpq', a', ha', o', hd'⟩ := hK'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq hp0 hpq ha
  obtain ⟨σ', hσ'⟩ := Diagram.exists_units_fraction_eq hp0 hpq' ha'
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_carrier hp0
    (by rintro rfl; exact Int.not_odd_zero hq) (by rintro rfl; exact Int.not_odd_zero hq')
    hσ hσ' hc hd hd'
  exact ⟨g, TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg isOpen_univ fun _ => rfl,
    hgi⟩

end Knot
