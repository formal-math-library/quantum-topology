/-
The Smith conjecture reduced to maps of prime period with a knot as fixed set.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Knot.SmithConjecture.Proofs
import Canon.Lemmas.Knot.Periodic.PrimePeriod
import Canon.Lemmas.Knot.Periodic.Unknotted

/-!
# Reduction of the Smith conjecture to prime periods

A power of prime order of a periodic map that fixes a knot pointwise has exactly the knot as fixed
set.  So the Smith conjecture follows once no orientation-preserving diffeomorphism of prime
period has a non-trivial knot as fixed set.

## Main results

* `SmithConjecture.isUnknotted_of_forall_fixed_of_primePeriod`
* `SmithConjecture.fixedPoints_isUnknotted_of_primePeriod`
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SmithConjecture

variable
  (hno : ∀ (K : Knot.Link (𝓡 3) S3 1) (g : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (p : ℕ), p.Prime →
    (⇑g)^[p] = id → ⇑g ≠ id →
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g →
    fixedPoints g = K.carrier → Canon.IsUnknotInSphere K.carrier)

include hno in
/-- If maps of prime period fix only unknots, a knot fixed pointwise by a periodic
orientation-preserving diffeomorphism is isotopic to the unknot. -/
theorem isotopicB_unknot_of_primePeriod (K : Knot.Link (𝓡 3) S3 1)
    (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hne : ⇑h ≠ id) (n : ℕ) (hn : n ≠ 0) (hper : (⇑h)^[n] = id)
    (hK : ∀ x ∈ K.carrier, h x = x) : K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨p, g, hp, hgper, hgne, hgor, hgfix⟩ := Knot.exists_prime_period h hor n hn hper hne K hK
  exact Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2
    (hno K g p hp hgper hgne hgor hgfix)

include hno in
/-- The second statement of the Smith conjecture follows from the case of prime
period with the knot as fixed set. -/
theorem isUnknotted_of_forall_fixed_of_primePeriod (K : Knot.Link (𝓡 3) S3 1)
    (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hne : ⇑h ≠ id) (n : ℕ) (hn : 2 ≤ n) (hper : (⇑h)^[n] = id)
    (hK : ∀ x ∈ K.carrier, h x = x) :
    (∃ D : Set S3, Manifold3.IsSmoothDisc D K.carrier) ∧
      ∃ γ : ℝ → S3,
        Knot.SmoothAmbientIsotopic (𝓡 3) (K 0) γ ∧ Set.range γ = Knot.sphereUnknot :=
  (isotopicB_unknot_of_primePeriod hno K h hor hne n (by omega) hper hK).unknot_consequences.2

include hno in
/-- The first statement of the Smith conjecture follows from the case of prime
period with the knot as fixed set. -/
theorem fixedPoints_isUnknotted_of_primePeriod (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (fixedPoints h).Nonempty) :
    (∃ K : Knot.Link (𝓡 3) S3 1, K.carrier = fixedPoints h) ∧
      (∃ g : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, g '' fixedPoints h = Knot.sphereUnknot) ∧
      ∃ D : Set S3, Manifold3.IsSmoothDisc D (fixedPoints h) := by
  obtain ⟨-, -, K, hK⟩ := fixedPoints_isKnot_proved h hor n hn hper hne hfix
  have hiso := isotopicB_unknot_of_primePeriod hno K h hor hne n (by omega) hper
    fun x hx => hK.le hx
  obtain ⟨hg, hD, -⟩ := hiso.unknot_consequences
  exact ⟨⟨K, hK⟩, hK ▸ hg, hK ▸ hD⟩

end SmithConjecture
