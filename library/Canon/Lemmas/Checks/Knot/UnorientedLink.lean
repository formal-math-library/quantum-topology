/-
Unoriented links are subsets of space, up to ambient diffeomorphisms.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.OrientedImage

/-!
# Equivalence of unoriented links

An unoriented link is often a compact submanifold `K` of space, and two such links are equivalent
if an orientation-preserving diffeomorphism of space carries one to the other.  The library
parametrises links and allows relabellings, reversals of components and isotopies.  For links of
`ℝ³`, and of every finite-dimensional space, the two relations agree.

## Main result

* `Checks.UnorientedLink.unorientedEquivalent_iff_exists_image_eq`
-/

open Knot
open scoped Manifold ContDiff

namespace Checks.UnorientedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Unoriented links as subsets of space.** Two links are equivalent as unoriented links exactly
when some orientation-preserving diffeomorphism of the space maps the one subset onto the other. -/
theorem unorientedEquivalent_iff_exists_image_eq {L L' : Link 𝓘(ℝ, E) E n} :
    L.UnorientedEquivalent L' ↔ ∃ Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ Φ '' L.carrier = L'.carrier := by
  constructor
  · rintro ⟨σ, ε, h⟩
    obtain ⟨Φ, hΦ, rfl⟩ := h.exists_mapDiffeo
    exact ⟨Φ, hΦ, by simp [Link.carrier_mapDiffeo]⟩
  · rintro ⟨Φ, hΦ, h⟩
    exact (Link.isotopic_mapDiffeo_of_det_pos L Φ hΦ).symm.equivalent.unorientedEquivalent.trans
      (Link.unorientedEquivalent_of_carrier_eq _ _ ((L.carrier_mapDiffeo Φ).trans h))

end Checks.UnorientedLink
