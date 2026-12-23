/-
The hypotheses on single moves from the four invariance steps.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.Chain

/-!
# Single moves from the invariance steps

Invariance under isotopies, handleslides and stabilisations and independence of the complex
structure are all that the chains of moves need: data exist and two generic sets of paths meet.

## Main result

* `FloerAnalysis.BP.moveInputs_of_steps`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- **The inputs on single moves**, from the statements of the four steps. -/
theorem moveInputs_of_steps
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hstab : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface) →
      D'.IsAdmissible ∧ ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hind : ∀ (D D' : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
      ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding)) :
    MoveInputs where
  isotopy := hiso
  handleslide := hslide
  stabilisation := fun D D' z z' hz hD hs => (hstab D D' z z' hz hD hs).2
  diffeomorphism := fun D D' e z he hD hz A A' => hind D D' e he hD A A' z hz
  nonempty_data := Diag.nonempty_analyticData
  meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ

end FloerAnalysis.BP

end
