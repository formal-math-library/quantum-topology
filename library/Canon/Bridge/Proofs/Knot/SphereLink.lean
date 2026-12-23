import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SpherePole
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.SmoothKnot
import Canon.Knot.LinkSubset
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy

/-!
# Links of the 3-sphere as parametrized links, as images and as links of space

Every link of the 3-sphere is isotopic to the link `Knot.Link.toSphere` of a link of `ℝ³`, whose
period-one form has a sphere image ambient isotopic to the image of the given link
(`Knot.Link.exists_isotopicB_areAmbientIsotopic_sphereImage`). Isotopy of links of the sphere is
read in the period-one forms, and equivalent links have ambient isotopic images.
No converse from homeomorphisms of the sphere
to smooth isotopy is claimed.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot

namespace Link

variable {n : ℕ}

/-- The change of parameter and a numbering of the components do not change the image. -/
theorem carrier_ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    (ofPeriodOne M e).carrier = M.image := by
  have hp : Function.Surjective fun t : ℝ => (2 * π)⁻¹ * t :=
    fun y => ⟨2 * π * y, inv_mul_cancel_left₀ (by positivity) y⟩
  change (⋃ i, Set.range (M.curve (e i) ∘ fun t : ℝ => (2 * π)⁻¹ * t)) = M.image
  simp only [hp.range_comp]
  exact e.surjective.iUnion_comp fun j => Set.range (M.curve j)

/-- The sphere image of a link of period one is the image of its link in the 3-sphere. -/
theorem sphereImage_eq_carrier_toSphere (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    M.sphereImage = (ofPeriodOne M e).toSphere.carrier := by
  rw [← sphereImage_toPeriodOne, Canon.Link.sphereImage, Canon.Link.sphereImage,
    image_toPeriodOne, carrier_ofPeriodOne]

/-- Links of the sphere that are equivalent, with unnumbered unoriented components, have ambient
isotopic images. -/
theorem UnorientedEquivalent.ambientIsotopic_carrier
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.UnorientedEquivalent L') : AmbientIsotopic L.carrier L'.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨σ, ε, h⟩ := h
  simpa only [carrier_reorient, carrier_reindex] using h.ambientIsotopic_carrier_sphere

/-- Links of the sphere that are equivalent, with unnumbered unoriented components, have images
related by an isotopy given by a homeomorphism of the cylinder. -/
theorem UnorientedEquivalent.areAmbientIsotopic_carrier
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.UnorientedEquivalent L') : Canon.AreAmbientIsotopic L.carrier L'.carrier :=
  areAmbientIsotopic_of_ambientIsotopic h.ambientIsotopic_carrier

/-- Isotopic links of the sphere have images related by an isotopy given by a homeomorphism of
the cylinder. -/
theorem IsotopicB.areAmbientIsotopic_carrier
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    Canon.AreAmbientIsotopic L.carrier L'.carrier :=
  h.equivalent.unorientedEquivalent.areAmbientIsotopic_carrier

/-- A link of the sphere that misses the pole is the link of a link of space, whose period-one
form has the same image in the sphere. -/
theorem exists_toSphere_eq_sphereImage_eq
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Canon.SphereThree.northPole ∉ L.carrier) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, k.toSphere = L ∧
        k.toPeriodOne.sphereImage = L.carrier := by
  obtain ⟨k, hk, -⟩ := exists_toSphere_eq L fun i t e =>
    h ((spherePole_eq_northPole ▸ e) ▸ apply_mem_carrier L i t)
  exact ⟨k, hk, hk ▸ sphereImage_toPeriodOne k⟩

/-- Every link of the sphere is isotopic to the link of a link of space, whose period-one form
has a sphere image ambient isotopic to the image of the given link. -/
theorem exists_isotopicB_areAmbientIsotopic_sphereImage
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB k.toSphere ∧
      Canon.AreAmbientIsotopic L.carrier k.toPeriodOne.sphereImage := by
  obtain ⟨k, hk⟩ := exists_isotopic_toSphere L
  exact ⟨k, hk, (sphereImage_toPeriodOne k).symm ▸ hk.areAmbientIsotopic_carrier⟩

/-- The image of a knot of the sphere is ambient isotopic to the sphere image of a knot of period
one, the period-one form of a knot of space to whose link the given one is isotopic. -/
theorem exists_knot_areAmbientIsotopic_carrier
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB k.toSphere ∧
      Canon.AreAmbientIsotopic L.carrier k.toPeriodOneKnot.1.sphereImage :=
  exists_isotopicB_areAmbientIsotopic_sphereImage L

variable {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Equivalence of unoriented links of the sphere is unoriented isotopy of the period-one forms
of links of space that represent them. -/
theorem unorientedEquivalent_iff_isIsotopicUnoriented_toPeriodOne (h : L.IsotopicB k.toSphere)
    (h' : L'.IsotopicB k'.toSphere) :
    L.UnorientedEquivalent L' ↔
      k.toPeriodOne.IsIsotopicUnoriented k'.toPeriodOne := by
  rw [isIsotopicUnoriented_toPeriodOne_iff, ← unorientedEquivalent_toSphere_iff]
  exact ⟨fun e => h.symm.equivalent.unorientedEquivalent.trans
      (e.trans h'.equivalent.unorientedEquivalent),
    fun e => h.equivalent.unorientedEquivalent.trans
      (e.trans h'.symm.equivalent.unorientedEquivalent)⟩

/-- A link of the sphere isotopic to the link of a link of space is equivalent, as an unoriented
link, to every link with the same image as the latter. -/
theorem IsotopicB.unorientedEquivalent_of_carrier_eq (h : L.IsotopicB k.toSphere)
    (hL : L'.carrier = k.toPeriodOne.sphereImage) : L.UnorientedEquivalent L' :=
  h.equivalent.unorientedEquivalent.trans (unorientedEquivalent_of_carrier_eq_sphere _ _
    ((sphereImage_toPeriodOne k).symm.trans hL.symm))

end Link

end Knot
