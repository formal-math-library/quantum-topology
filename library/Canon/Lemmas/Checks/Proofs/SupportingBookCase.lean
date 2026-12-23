/-
Contact structures with an open book as in the independence of the contact class.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Proofs.Existence
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.ConnectedBinding
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedBook

/-!
# Open books with connected binding off a point

Every closed based three-manifold has a contact form, and every contact form on it is supported by
an open book whose binding is a knot off the base point and whose pages have genus at least two.
So the hypotheses of the independence of the contact class from the open book hold together on
every closed connected oriented three-manifold.

## Main statements

* `Checks.SupportingBookCase.exists_supportingOpenBook`.
* `Checks.SupportingBookCase.exists_contactForm_supportingOpenBook`.
-/

open Set Function FloerAnalysis Manifold3 FurtherProofs.ContactClass
open scoped Manifold ContDiff

namespace Checks.SupportingBookCase

variable (X : BasedThreeManifold)

/-- Every contact form on a closed based three-manifold is supported by an open book whose binding
is a knot off the base point and whose pages have genus at least two. -/
theorem exists_supportingOpenBook {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm X.orientation α) :
    ∃ (K : Knot.Link (𝓡 3) X.carrier 1) (π : X.carrier → ℂ) (g : ℕ),
      IsSupportingOpenBook X.orientation α K π ∧ 2 ≤ g ∧
        Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧ X.basepoint ∉ range (K 0) := by
  obtain ⟨K, π, g, hK, hg, hP⟩ := HalfTwist.exists_supportingOpenBook_connected hα
  obtain ⟨p, hp⟩ : ∃ p, p ∉ range (K 0) :=
    let ⟨⟨p, hp⟩⟩ := (Surface.IsOfType.connectedSpace hP).toNonempty
    ⟨p, hp.2⟩
  obtain ⟨φ, hφ, -, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ p) (mem_univ X.basepoint)
  obtain ⟨ψ, hψ, h0, h1⟩ := hφi.exists_family
  have hi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ :=
    ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  obtain rfl : ψ 1 = φ := Diffeomorph.ext h1
  have hmem : ∀ q, q ∈ range (K.mapDiffeo (ψ 1) 0) ↔ (ψ 1).symm q ∈ range (K 0) := fun q => by
    simpa only [mem_iUnion, Fin.exists_fin_one] using
      mem_iUnion_range_mapDiffeo (L := K) (ψ 1) q
  refine ⟨K.mapDiffeo (ψ 1), π ∘ (ψ 1).symm, g, isSupportingOpenBook_mapDiffeo hi hK, hg,
    hP.of_homeomorph ?_, fun h => hp ?_⟩
  · refine (ψ 1).toHomeomorph.subtype fun q => ?_
    have hq : (ψ 1).symm ((ψ 1).toHomeomorph q) = q := (ψ 1).symm_apply_apply q
    exact and_congr (by rw [mem_ofPred_eq, mem_ofPred_eq, comp_apply, hq])
      (not_congr (by rw [hmem, hq]))
  · rwa [hmem, ← hφ, (ψ 1).symm_apply_apply] at h

/-- On every closed based three-manifold there are a contact form and an open book that supports
it, with connected binding off the base point and pages of genus at least two: the hypotheses of
`FarFloer.ContactIndependence.openBookClass_eq` hold together. -/
theorem exists_contactForm_supportingOpenBook :
    ∃ (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (K : Knot.Link (𝓡 3) X.carrier 1) (π : X.carrier → ℂ) (g : ℕ),
      IsContactForm X.orientation α ∧ IsSupportingOpenBook X.orientation α K π ∧ 2 ≤ g ∧
        Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧ X.basepoint ∉ range (K 0) := by
  obtain ⟨α, hα⟩ := GaugeAnalysis.exists_isContactForm X.orientation
  obtain ⟨K, π, g, h⟩ := exists_supportingOpenBook X hα
  exact ⟨α, K, π, g, hα, h⟩

end Checks.SupportingBookCase
