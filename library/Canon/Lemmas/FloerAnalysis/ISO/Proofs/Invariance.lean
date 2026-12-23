/-
Invariance under isotopy from the theorem on triangles and the band models.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.FloerAnalysis.TriangleLevels
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ISO.Assembly

/-!
# Invariance under isotopy, assembled

With independence of the complex structure and the vanishing square of the hat differential
proved, invariance of the hat complex under isotopy rests on the theorem on triangles and the
models of short steps alone.

## Main result

* `FloerAnalysis.Isotopy.areEquivalent_of_triangles_and_models`: the invariance.
-/

open Set HeegaardFloer
open scoped Manifold TensorProduct

noncomputable section

namespace FloerAnalysis.Isotopy

/-- **Invariance under isotopy**, from the theorem on triangles and the models of short steps. -/
theorem areEquivalent_of_triangles_and_models
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hmodels : HasBandModels) (D D' : PointedDiagram) (z : Finset D.Surface)
    (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  areEquivalent_of_isIsotopic
    (fun E E' e he hE A A' w hw =>
      areEquivalentForGenericPaths_of_offCurves E E' e he hE A A' w hw)
    (fun E hE A => by
      obtain ⟨G, hGδ, hG, hP⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved E hE A
      exact ⟨G, hGδ, hG, fun J hJ => (hP J hJ).2.2.1⟩)
    htri hmodels hz hD hD' h data data'

end FloerAnalysis.Isotopy

end
