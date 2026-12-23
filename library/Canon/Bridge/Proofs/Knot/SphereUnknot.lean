/-
Knots of the 3-sphere whose images are ambient isotopic, and the recognition of the unknot.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Other.Proofs.Lemmas.Knot.Genus.Isotopic

/-!
# Knot types of the 3-sphere from subsets

Two knots of the 3-sphere whose images are ambient isotopic are isotopic up to the direction, so
a knot is isotopic to the unknot exactly when its image is an unknot of the sphere as a subset.

## Main results

* `Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier`
* `Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere`
-/

noncomputable section

open scoped Manifold
open Metric

namespace Knot.Link

/-- Knots of `ℝ³` with ambient isotopic images in the 3-sphere are isotopic up to the
direction. -/
theorem isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere
    {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : AmbientIsotopic k.toSphere.carrier k'.toSphere.carrier) :
    k.IsotopicB k' ∨ k.reverse.IsotopicB k' := by
  have h' : Canon.AreAmbientIsotopic k.toPeriodOneKnot.1.sphereImage
      k'.toPeriodOneKnot.1.sphereImage := by
    rw [show k.toPeriodOneKnot.1 = k.toPeriodOne from rfl,
      show k'.toPeriodOneKnot.1 = k'.toPeriodOne from rfl, sphereImage_toPeriodOne,
      sphereImage_toPeriodOne]
    exact areAmbientIsotopic_of_ambientIsotopic h
  rcases k.toPeriodOneKnot.isIsotopic_or_reverse_of_areAmbientIsotopic h' with h₁ | h₁
  · exact Or.inl (isIsotopic_toPeriodOne_iff.1 h₁)
  · refine Or.inr (isIsotopic_toPeriodOne_iff.1 ?_)
    rw [toPeriodOne_reverse]
    exact h₁

/-- Knots of the 3-sphere with ambient isotopic images are isotopic up to the direction. -/
theorem isotopicB_or_reverse_of_ambientIsotopic_carrier
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : AmbientIsotopic K.carrier K'.carrier) :
    K.IsotopicB K' ∨ K.reverse.IsotopicB K' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, hk⟩ := exists_isotopic_toSphere K
  obtain ⟨k', hk'⟩ := exists_isotopic_toSphere K'
  rcases isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere
      ((hk.ambientIsotopic_carrier_sphere.symm.trans h).trans
        hk'.ambientIsotopic_carrier_sphere) with h₁ | h₁
  · exact Or.inl ((hk.trans h₁.toSphere).trans hk'.symm)
  · refine Or.inr ((hk.reverse.trans ?_).trans hk'.symm)
    rw [← toSphere_reverse]
    exact h₁.toSphere

/-- A knot of the 3-sphere is isotopic to the unknot exactly when its image is an unknot of the
sphere as a subset. -/
theorem isotopicB_unknot_toSphere_iff_isUnknotInSphere
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    K.IsotopicB unknot.toSphere ↔ Canon.IsUnknotInSphere K.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [isUnknotInSphere_iff, ← OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
  refine ⟨fun h => h.ambientIsotopic_carrier_sphere.symm, fun h => ?_⟩
  rcases isotopicB_or_reverse_of_ambientIsotopic_carrier h with h₁ | h₁
  · exact h₁.symm
  · rw [← toSphere_reverse] at h₁
    exact h₁.symm.trans unknot_isotopic_reverse.toSphere.symm

end Knot.Link
