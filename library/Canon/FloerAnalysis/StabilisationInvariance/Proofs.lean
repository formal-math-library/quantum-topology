/-
Proof that stabilisation keeps admissibility and the hat complex.
-/
import Canon.FloerAnalysis.StabilisationInvariance.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.FromHandleslide

/-!
# Invariance under stabilisation, proved

A stabilisation of an admissible diagram is admissible and has an equivalent hat complex for
generic paths.

## Main results

* `FloerAnalysis.stabilisation_invariance_proved`: the theorem.
-/

open Set

namespace FloerAnalysis

/-- Stabilisation keeps admissibility and the hat complex.

Route: Ozsváth and Szabó, Theorem 10.1 at the level of the hat complex.  A connected sum in any
region is moved across upper circles into a region of a basepoint by handleslides and
diffeomorphisms (`Stab.stabilisation_invariance_of_handleslide`), where the complex of the sum is
that of the diagram by the independence of the complex structure and of the path.  Handleslides
keep the hat complex by the chain maps and the associativity of triangles
(`HS.areEquivalent_of_triangleFacts` with `triangles_and_associativity_proved`). -/
theorem stabilisation_invariance_proved (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible)
    (hStab : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D'.IsAdmissible ∧
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreEquivalentForGenericPaths data ∅ data' ∅ ∧
          (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
            AreEquivalentForGenericPaths data z data' z') := by
  have hslide : Stab.HasHandleslideInvariance :=
    HS.areEquivalent_of_triangleFacts fun M Δ w hM hw hv =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ w hw hM hv).2.2
  obtain ⟨hadm, heq⟩ := Stab.stabilisation_invariance_of_handleslide hslide D D' z z' hz hD hStab
  exact ⟨hadm, fun data data' => (heq data data').invariance⟩

end FloerAnalysis
