/-
Schubert's oriented two-bridge links, without their orientations.
-/
import Canon.Bridge.Proofs.Knot.OrientedPlatPosition
import Canon.Lemmas.Diagram.RationalFraction

/-!
# Schubert's oriented two-bridge links, without their orientations

`Knot.IsSchubertTwoBridge p q` is given by Schubert's normal form and `Knot.IsTwoBridgeLink p q` by
the closure of a rational tangle.  For odd `q` the oriented links of the first notion are, without
their orientations, the links of the second with the parameters `p` and `-q`.

## Main results

* `Knot.orientationPreservingEquivalent_of_isSchubertTwoBridge_of_isTwoBridgeLink`
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- Schubert's oriented link `b(p, q)` is, without its orientation, the numerator closure of a
rational tangle of fraction `-p / q`: an orientation-preserving homeomorphism of the sphere carries
the one onto the other.  Both are plats of twist words, with fractions that agree up to the sign of
numerator and denominator. -/
theorem orientationPreservingEquivalent_of_isSchubertTwoBridge_of_isTwoBridgeLink {p : ℕ} {q : ℤ}
    (hp : 0 < p) {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (hK : IsSchubertTwoBridge p q K) (hK' : IsTwoBridgeLink p (-q) K') :
    OrientationPreservingEquivalent K.carrier K'.carrier := by
  have hq : q ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero hK.2.1
  obtain ⟨l, g, hl, hg, hgi, -⟩ := TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge hK
  obtain ⟨hpq, a, ha, o, hd⟩ := hK'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq hp0 hpq ha
  obtain ⟨g', hg', hgi'⟩ := TwoBridgeCover.exists_isotopicB_refl_image_carrier_platSet
    (Diagram.loops_numerator_rationalTangle (by simp [hσ, hp.ne']) (by simp [hσ, hq])) hd
  obtain ⟨ε, e1, e2⟩ := TwoBridgeCover.continuedFractionPair_zero_cons_neg a
  obtain ⟨h, hh, himg⟩ := TwoBridgeCover.exists_isotopicB_refl_image_platSet l
    (0 :: a.map Neg.neg) (ε * σ) (by rw [e1, hσ, hl]; push_cast; ring) (Or.inl ⟨0, by
      have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      rw [e2, hσ, hl]
      push_cast
      linear_combination q * (σ : ℤ) ^ 2 * hu ε + q * hu σ⟩)
  refine ⟨(g.trans h).trans g'.symm, TwoBridgeCover.preservesSphereOrientation_trans
    (TwoBridgeCover.preservesSphereOrientation_trans hg
      (TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hh isOpen_univ fun _ => rfl))
    (TwoBridgeCover.preservesSphereOrientation_symm
      (TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg' isOpen_univ fun _ => rfl)), ?_⟩
  rw [show ⇑((g.trans h).trans g'.symm) = g'.symm ∘ h ∘ g from rfl, Set.image_comp, Set.image_comp,
    hgi, himg, ← hgi']
  exact g'.toEquiv.symm_image_image _

end Knot
