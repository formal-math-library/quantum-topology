/-
Oriented two-bridge links with congruent fractions are equivalent: proof.
-/
import Canon.Bridge.Proofs.Knot.OrientedPlatPosition
import Canon.Knot.TwoBridgeLink.Statements

/-!
# Oriented two-bridge links with congruent fractions are equivalent: proof

`Knot.orientedLinkEquivalent_of_isSchubertTwoBridge_proved`.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n n' : ℕ}

/-- If `q`, `q'` are odd and `q' ≡ q` or `q q' ≡ 1` modulo `2p`, Schubert's oriented links `b(p, q)`
and `b(p, q')` have the same number of components and are equivalent as oriented links, components
permutable.

Route: plats take the place of Schubert's comparison of normal forms.  Each link is carried by an
orientation-preserving homeomorphism onto the plat of a twist word, where it crosses the equator
with both upper chords run alike
(`Knot.TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge`). For fractions that are
congruent or inverse modulo `2p` the homeomorphism between the plats can be chosen to keep this rule
(`Knot.TwoBridgeCover.exists_isotopicB_refl_image_platSet_sign`), as the gluing maps then move the
four corners by a first row congruent to `(1, 0)` modulo two; for inverse fractions it first
exchanges the upper and the lower chords, as Schubert exchanges the bridges
(`Knot.TwoBridgeCover.exists_isotopicB_refl_image_plat_swap`).  The rule fixes the direction of
every component (`Knot.TwoBridgeCover.exists_orderIso_of_crossesLikePlat`). -/
theorem orientedLinkEquivalent_of_isSchubertTwoBridge_proved {p : ℕ} {q q' : ℤ} (hp : 1 ≤ p)
    (_ : Odd q) (hq' : Odd q')
    (hc : q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p])
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (hK : IsSchubertTwoBridge p q K) (hK' : IsSchubertTwoBridge p q' K') :
    ∃ e : n = n', OrientedLinkEquivalent K (K'.sublink (finCongr e).toEmbedding) := by
  obtain ⟨l, g, hl, hg, hgi, hgK, hmeet⟩ :=
    TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge hK
  obtain ⟨l', g', hl', hg', hgi', hgK', -⟩ :=
    TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge hK'
  obtain ⟨h, σ, hσ, hh, himg, h2, h0⟩ :=
    TwoBridgeCover.exists_isotopicB_refl_image_platSet_sign l l' 1
      (by simp [hl]; omega) (by rwa [hl']) (by simp [hl, hl']) (by
        simp only [hl, hl', Units.val_one, one_mul]
        exact hc.imp (fun e => e.symm.dvd) fun e => by
          rw [mul_comm q']
          exact e.symm.dvd)
  have hhK : TwoBridgeCover.CrossesLikePlat fun i t => g.trans h (K i t) :=
    hgK.comp hσ (fun i t => h2 _) fun i t ht =>
      h0 _ (hgi ▸ Set.mem_image_of_mem g (K.apply_mem_carrier i t)) ht
  obtain ⟨e, τ, θ, hθ, hθK⟩ := TwoBridgeCover.exists_orderIso_of_crossesLikePlat (g.trans h) g'
    (by rw [hgi', ← himg, ← hgi, Set.image_image]; rfl) hhK hgK' fun i => by
      obtain ⟨t, ht⟩ := hmeet i
      exact ⟨t, by rw [← sign_eq_zero_iff, Homeomorph.trans_apply, h2, ht, sign_zero, mul_zero]⟩
  exact ⟨e, (g.trans h).trans g'.symm, τ, θ,
    TwoBridgeCover.preservesSphereOrientation_trans
      (TwoBridgeCover.preservesSphereOrientation_trans hg
        (TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hh isOpen_univ fun _ => rfl))
      (TwoBridgeCover.preservesSphereOrientation_symm hg'),
    hθ, fun i t => g'.symm_apply_eq.2 (hθK i t)⟩

end Knot
