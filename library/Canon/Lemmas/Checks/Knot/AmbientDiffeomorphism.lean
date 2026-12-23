/-
Diffeomorphisms of space, mirror images and trivial knots.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Checks.Knot.UnorientedLink
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.SkeinTriple.Mirror

/-!
# Diffeomorphisms of space, mirror images and trivial knots

A diffeomorphism of `ℝ³` preserves the orientation at every point or reverses it at every point.
If it preserves the orientation, every link is isotopic to its image; if it reverses the
orientation, the image is isotopic to the mirror image, whatever the diffeomorphism is: the
reflection in a plane or in a point, or any other involution.  A knot is trivial exactly when some
diffeomorphism of space, of either kind, carries its image onto the unit circle of a plane.

## Main results

* `Checks.AmbientDiffeomorphism.mapDiffeo_isotopicB_mirror`: the image of a link under a
  diffeomorphism that reverses the orientation at one point is isotopic to the mirror image.
* `Checks.AmbientDiffeomorphism.isUnknot_iff_exists_image_eq`: the trivial knots as subsets of
  space.
-/

open Knot
open scoped Manifold ContDiff

namespace Checks.AmbientDiffeomorphism

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- A diffeomorphism of space preserves the orientation everywhere or reverses it everywhere. -/
theorem det_fderiv_pos_or_neg (Φ : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) :
    (∀ x, 0 < (fderiv ℝ Φ x).det) ∨ ∀ x, (fderiv ℝ Φ x).det < 0 := by
  have hcont : Continuous fun x => (fderiv ℝ Φ x).det :=
    ContinuousLinearMap.continuous_det.comp
      ((contMDiff_iff_contDiff.1 Φ.contMDiff).continuous_fderiv (by simp))
  have hne : ∀ x, (fderiv ℝ Φ x).det ≠ 0 := fun x h0 => by
    have hcomp : (fderiv ℝ Φ.symm (Φ x) : E3 →ₗ[ℝ] E3) ∘ₗ (fderiv ℝ Φ x : E3 →ₗ[ℝ] E3) =
        LinearMap.id := by
      have h1 := (contMDiff_iff_contDiff.1 Φ.symm.contMDiff).differentiable (by simp) (Φ x)
      have h2 := (contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) x
      have h3 := (h1.hasFDerivAt.comp x h2.hasFDerivAt).fderiv
      have h4 : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
      rw [h4, fderiv_id] at h3
      exact LinearMap.ext fun v => (congrArg (fun T : E3 →L[ℝ] E3 => T v) h3).symm
    have hdet := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at hdet
    exact zero_ne_one ((mul_eq_zero_of_right _ h0).symm.trans hdet)
  rcases lt_or_gt_of_ne (hne 0) with h | h
  · refine Or.inr fun x => lt_of_not_ge fun hx => ?_
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h.le⟩ ⟨x, hx⟩
    exact hne y hy
  · refine Or.inl fun x => lt_of_not_ge fun hx => ?_
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, hx⟩ ⟨0, h.le⟩
    exact hne y hy

/-- **Mirror images do not depend on the mirror.**  Every diffeomorphism of space that reverses
the orientation carries a link to a link isotopic to its mirror image. -/
theorem mapDiffeo_isotopicB_mirror (L : Link 𝓘(ℝ, E3) E3 n)
    (Φ : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) {x₀ : E3} (hΦ : (fderiv ℝ Φ x₀).det < 0) :
    (L.mapDiffeo Φ).IsotopicB L.mirror := by
  have hneg : ∀ x, (fderiv ℝ Φ x).det < 0 :=
    (det_fderiv_pos_or_neg Φ).resolve_left fun h => lt_asymm hΦ (h x₀)
  let M : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 := mirrorMap.toDiffeomorph
  have hpos : ∀ x, 0 < (fderiv ℝ (M.trans Φ) x).det := fun x => by
    have h2 := ((contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp)
      (mirrorMap x)).hasFDerivAt
    have h3 : fderiv ℝ (M.trans Φ) x = (fderiv ℝ Φ (mirrorMap x)).comp (mirrorMap : E3 →L[ℝ] E3) :=
      (h2.comp x mirrorMap.hasFDerivAt).fderiv
    have h4 : ((fderiv ℝ Φ (mirrorMap x)).comp (mirrorMap : E3 →L[ℝ] E3)).det =
        (fderiv ℝ Φ (mirrorMap x)).det * -1 :=
      (LinearMap.det_comp _ _).trans (congrArg _ det_mirrorMap)
    rw [h3, h4]
    linarith [hneg (mirrorMap x)]
  have h := Link.isotopic_mapDiffeo_of_det_pos L.mirror (M.trans Φ) hpos
  refine (Link.IsotopicB.of_eq (Link.ext fun i t => ?_)).trans h
  exact congrArg Φ (mirrorMap_mirrorMap (L i t)).symm

/-- **Trivial knots as subsets of space.**  A knot is trivial exactly when some diffeomorphism of
space carries its image onto the unit circle of the plane `z = 0`.  The diffeomorphism may reverse
the orientation of space, and no parametrization of the knot enters. -/
theorem isUnknot_iff_exists_image_eq (K : Link 𝓘(ℝ, E3) E3 1) :
    K.IsUnknot ↔ ∃ Φ : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3,
      Φ '' K.carrier = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  have hcircle : unknot.carrier = {p : E3 | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} :=
    Set.ext fun p => mem_carrier_unknot_iff
  rw [← hcircle]
  constructor
  · intro h
    obtain ⟨Φ, -, hΦ⟩ := UnorientedLink.unorientedEquivalent_iff_exists_image_eq.1
      (Link.IsotopicB.equivalent h).unorientedEquivalent
    exact ⟨Φ, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    have h1 : (K.mapDiffeo Φ).IsotopicB unknot := by
      rcases Link.unorientedEquivalent_iff.1 (Link.unorientedEquivalent_of_carrier_eq
        (K.mapDiffeo Φ) unknot ((K.carrier_mapDiffeo Φ).trans hΦ)) with h | h
      · exact h
      · exact (Link.reverse_reverse (K.mapDiffeo Φ) ▸ h.reverse).trans unknot_isotopic_reverse.symm
    rcases det_fderiv_pos_or_neg Φ with h | h
    · exact (Link.isotopic_mapDiffeo_of_det_pos K Φ h).symm.trans h1
    · have h2 := ((mapDiffeo_isotopicB_mirror K Φ (h 0)).symm.trans h1).mirror
      rw [mirror_unknot_eq] at h2
      refine (Link.IsotopicB.of_eq (Link.ext fun i t => ?_)).trans h2
      exact (mirrorMap_mirrorMap (K i t)).symm

end Checks.AmbientDiffeomorphism
