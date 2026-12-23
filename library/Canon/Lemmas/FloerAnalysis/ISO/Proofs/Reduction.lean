/-
Invariance under isotopy from the theorem on triangles.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Invariance under isotopy, reduced

The linearised equation of a triangle of the complex structure is Fredholm of the index of its
class, so the models of short steps exist, and invariance of the hat complex under isotopy follows
from the facts of the theorem on triangles alone.

## Main results

* `FloerAnalysis.Isotopy.hasBandModels`: the models of short steps.
* `FloerAnalysis.Isotopy.areEquivalent_of_triangles`: the invariance.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal

noncomputable section

namespace FloerAnalysis.Isotopy

/-- **The models of short steps exist.** -/
theorem hasBandModels : HasBandModels := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact hasBandModels_of_fredholm (p := 4) (by norm_num) (by norm_num)
    fun _ Δ i j l hij hjl hil => Δ.hasTriangleFredholm_and_index_complexStructurePath (p := 4)
      (by norm_num) (by norm_num) hij hjl hil 1

/-- **Invariance under isotopy**, from the facts of the theorem on triangles. -/
theorem areEquivalent_of_triangles
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ q ∈ z, ∀ i, q ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  areEquivalent_of_triangles_and_models htri hasBandModels D D' z z' hz hD hD' h data data'

end FloerAnalysis.Isotopy

end
