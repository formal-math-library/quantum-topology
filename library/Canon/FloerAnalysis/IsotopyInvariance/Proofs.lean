/-
Proof that the hat complex is invariant under isotopies of the circles.
-/
import Canon.FloerAnalysis.IsotopyInvariance.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Reduction

/-!
# Invariance of the hat complex under isotopy

The isotopy is cut into short steps, and each step is an equivalence by the theorem on triangles.

## Main result

* `FloerAnalysis.isotopy_invariance_proved`: the invariance.
-/

namespace FloerAnalysis

/-- Isotopic admissible diagrams have equivalent hat complexes, filtered at the further points.

Route: invariance under one short step, repeated, carried in the form with partners for every
choice of levels (`AreHatEquivalentForGenericPaths.invariance` returns the stated form). The
complex structure and the biholomorphism are removed by independence of the complex structure
(`areEquivalentForGenericPaths_of_offCurves`); an isotopy is cut into four moves of one family
each (`Isotopy.sameHat_of_isIsotopic`) and these into short steps, composed by
`Isotopy.SameHat.trans`; in a short step the triangle maps between the old and the new circles are
inverse up to homotopy (`Isotopy.stepInvariance_of_inputs`), by associativity from
`triangles_and_associativity_proved` and the counts of bands in `Isotopy.hasBandModels`; the
differentials square to zero by `hatDifferential_finite_comp_self_eq_zero_and_filtered_proved`.
Departures: no moving boundary conditions and no creation of pairs of crossings as in Theorem
7.3, Lemma 7.4 and Theorem 7.5; admissibility along the steps is kept by witnesses in place of
Lemma 5.8. -/
theorem isotopy_invariance_proved (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hIsotopic : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreEquivalentForGenericPaths data ∅ data' ∅ ∧
      (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
        AreEquivalentForGenericPaths data z data' z') :=
  (Isotopy.areEquivalent_of_triangles
    (fun M Δ w hM hw hv =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ w hw hM hv).2.2)
    D D' z z' hz hD hD' hIsotopic data data').invariance

end FloerAnalysis
