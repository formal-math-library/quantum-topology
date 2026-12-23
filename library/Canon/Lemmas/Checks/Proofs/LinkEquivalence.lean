import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.IsotopyExtensionLink

/-!
# Equivalent links are ambient isotopic

An orientation-preserving homeomorphism of the 3-sphere is the end of an isotopy that starts at the
identity. So two subsets of the sphere are equivalent under such homeomorphisms exactly when they
are ambient isotopic. When the subsets are smooth links, the isotopy can be chosen smooth.

## Main results

* `Checks.LinkEquivalence.orientationPreservingEquivalent_iff_ambientIsotopic`: the two relations
  agree on all subsets of the 3-sphere.
* `Checks.LinkEquivalence.orientationPreservingEquivalent_carrier_iff`: for smooth links they agree
  with smooth ambient isotopy.
-/

open Knot Metric
open scoped Manifold ContDiff

namespace Checks.LinkEquivalence

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Two subsets of the 3-sphere are related by a homeomorphism that preserves the orientation
exactly when they are ambient isotopic. -/
theorem orientationPreservingEquivalent_iff_ambientIsotopic {K K' : Set S3} :
    OrientationPreservingEquivalent K K' ↔ AmbientIsotopic K K' := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h, hc, h0, h1⟩ := Canon.exists_family_of_isotopicB
      (isotopicB_refl_of_homeomorphPreserves
        (homeomorphPreserves_iff_preservesSphereOrientation.2 hg))
    exact ⟨h, hc, Homeomorph.ext h0, congrArg (· '' K) (funext h1)⟩
  · rintro ⟨h, hc, h0, h1⟩
    exact ⟨h 1, Sphere.isOrientationPreserving_of_isotopy isOpen_univ (h := fun p => h p.2 p.1)
      (hc.comp continuous_swap) (fun t => (h t).injective) (fun x => by simp [h0]) fun _ => rfl, h1⟩

/-- Two smooth links of the 3-sphere are related by a homeomorphism that preserves the orientation
exactly when a smooth family of diffeomorphisms `h t` of the sphere exists, `h 0` mapping the first
link onto itself and `h 1` mapping it onto the second. -/
theorem orientationPreservingEquivalent_carrier_iff {m n : ℕ} (L : Link (𝓡 3) S3 m)
    (L' : Link (𝓡 3) S3 n) :
    OrientationPreservingEquivalent L.carrier L'.carrier ↔
      ∃ h : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S3 => h p.1 p.2) ∧
          h 0 '' L.carrier = L.carrier ∧ h 1 '' L.carrier = L'.carrier := by
  constructor
  · intro h
    obtain rfl := Link.eq_of_orientationPreservingEquivalent L L' h
    obtain ⟨σ, ε, hL⟩ := Link.unorientedEquivalent_of_orientationPreservingEquivalent L L' h
    obtain ⟨ψ, hψ, h0, h1⟩ := hL.exists_diffeomorph_family_sphere
    have e : ((L.reindex σ).reorient ε).carrier = L.carrier := by
      rw [Link.carrier_reorient, Link.carrier_reindex]
    refine ⟨ψ, hψ, ?_, ?_⟩
    · rw [h0]
      exact Set.image_id _
    · rw [← e]
      exact Link.image_carrier_eq_of_forall h1
  · rintro ⟨h, hc, h0, h1⟩
    refine orientationPreservingEquivalent_iff_ambientIsotopic.2
      ⟨fun t => ((h 0).symm.trans (h t)).toHomeomorph, ?_, ?_, ?_⟩
    · exact hc.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((h 0).symm.continuous.comp continuous_snd))
    · ext x
      simp
    · have e : (h 0).symm '' L.carrier = L.carrier := by
        conv_lhs => rw [← h0]
        exact (h 0).toEquiv.symm_image_image _
      exact (Set.image_comp (h 1) (h 0).symm L.carrier).trans ((congrArg (h 1 '' ·) e).trans h1)

end Checks.LinkEquivalence
