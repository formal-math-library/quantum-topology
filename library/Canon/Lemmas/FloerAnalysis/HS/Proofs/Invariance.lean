/-
Invariance under handleslides from the theorem on triangles.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.HS.Reduction
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Invariance under handleslides, assembled

With the square of the hat differential and the counts in nice diagrams proved, invariance of the
hat complex under handleslides rests, as that under isotopy, on the theorem on triangles and the
linearised equation of triangles.

## Main results

* `FloerAnalysis.HS.areEquivalent_of_triangles`: the invariance.
* `FloerAnalysis.HS.areEquivalent_of_triangleFacts`: the same, with the linearised equations of
  triangles supplied.
-/

open Set HeegaardFloer
open scoped Manifold TensorProduct ENNReal

noncomputable section

namespace FloerAnalysis.HS

/-- **Invariance under handleslides**, from the theorem on triangles, where the linearised
equations of triangles are Fredholm with the index of the class. -/
theorem areEquivalent_of_triangles {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts M z J K)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  have hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z' :=
    Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm hp hp' hfred)
  areEquivalentForGenericPaths_of_isHandleslide hiso
    (hasQuadruples_of_models
      (fun E hE A => by
        obtain ⟨G, hGδ, hG, hP⟩ :=
          hatDifferential_finite_comp_self_eq_zero_and_filtered_proved E hE A
        exact ⟨G, hGδ, hG, fun J hJ => (hP J hJ).2.2.1⟩)
      htri (hasQuadrupleModels_of_isotopy hp hp' hfred hiso))
    hz hD hD' h data data'

/-- **Invariance under handleslides**, from the theorem on triangles alone. -/
theorem areEquivalent_of_triangleFacts
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts M z J K)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' :=
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  areEquivalent_of_triangles (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    (fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath (by norm_num) ENNReal.ofNat_ne_top
        hij hjl hil 1)
    htri D D' z z' hz hD hD' h data data'

end FloerAnalysis.HS

end
