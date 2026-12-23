/-
Proof that the hat complex does not depend on the complex structure and the generic path.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Statements
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.Local

/-!
# Independence of the complex structure, proved

Paths regular for the hat complex are generic, any two of them for one choice of data give
equivalent complexes, and along a deformation of the complex structure the complexes are locally
constant.

## Main results

* `FloerAnalysis.areEquivalentForGenericPaths_of_offCurves`: the equivalence for any finite set.
* `FloerAnalysis.areEquivalentForGenericPaths_of_isPointedDiffeomorphism_proved`: the theorem.
-/

open scoped Manifold ContDiff ENNReal
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The hat complexes with the level of any finite set of points off the circles are equivalent
along a pointed diffeomorphism, for any data and generic paths, whether or not the set filters
them. -/
theorem areEquivalentForGenericPaths_of_offCurves (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hD : D.IsAdmissible) (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∧ p ∉ Set.range (D.upper i)) :
    AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hsame : ∀ D : PointedDiagram, D.IsAdmissible → ∀ (A : AnalyticData D) J J', A.IsPath J →
      A.IsPath J' → D.IsHatRegular 3 J → D.IsHatRegular 3 J' → ∀ z : Finset D.Surface,
        (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∧ p ∉ Set.range (D.upper i)) →
          AreHatEquivalent D J z D J' z := fun _ hD A _ _ hJ hJ' hr hr' z _ =>
    A.areEquivalent_of_two_isHatRegular hp hp' hD hJ hJ' hr hr' z
  exact areEquivalentForGenericPaths_of_local (fun D J => D.IsHatRegular 3 J)
    (fun _ _ A => A.holdsForGenericPath_isHatRegular hp hp') hsame
    D D' e he hD A A' z hz (fun F t₀ _ hJ₀ hr₀ =>
      F.eventually_exists_isHatRegular_areEquivalent A hp hp' hD z t₀ hJ₀ hr₀)

/-- **Independence of the complex structure and of the nearly symmetric path**, proved.

Route: Ozsváth and Szabó, Holomorphic disks, Theorem 6.1 and pp.48-50.  One complex structure
(`AnalyticData.areEquivalent_of_two_isHatRegular`): a generic family joins two paths
(transversality, `Continuation.exists_genericFamily`); by admissibility, Lemma 4.14 and
compactness its counts are finite (`Continuation.finite_classes_of_isAdmissible`,
`Continuation.finite_discs_of_index_zero`); the ends in index one, from compactness up to breaking
and gluing (`Continuation.exists_compactification_of_index_one`,
`Continuation.exists_gluing_disc_member`), make it a chain map; and this is an equivalence
(`UnipotentEquivalence.of_counts`).  Several complex structures: the counts persist under small
changes of the structure (`Persistence.eventually_card_unparametrizedModuli_eq`), and a
deformation joins any two structures (`areEquivalentForGenericPaths_of_local`).
Departures: no family of families and no chain homotopy between continuations: the continuation
map is unipotent for the filtration by levels, hence invertible; the deformation of the complex
structure replaces the connectedness of the space of allowed structures. -/
theorem areEquivalentForGenericPaths_of_isPointedDiffeomorphism_proved (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hD : D.IsAdmissible) (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∧ p ∉ Set.range (D.upper i)) :
    AreEquivalentForGenericPaths A ∅ A' ∅ ∧
      (D.VanishesOnPeriodic z →
        AreEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding)) :=
  have h := areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz
  ⟨h.invariance.1, fun hv => h.invariance.2 (Or.inl hv)⟩

end FloerAnalysis
