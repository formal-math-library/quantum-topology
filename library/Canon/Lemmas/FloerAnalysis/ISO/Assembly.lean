/-
Invariance under isotopy from the theorems it rests on.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.ISO.FourMoves
import Canon.Lemmas.FloerAnalysis.ISO.Step

/-!
# Invariance under isotopy

Given independence of the complex structure, the vanishing square of the hat differential, the
facts that a quadruple takes from the theorem on triangles and the band models, isotopic
admissible diagrams have equivalent hat complexes.

## Main result

* `FloerAnalysis.Isotopy.areEquivalent_of_isIsotopic`: the invariance.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

/-- **Invariance under isotopy**, from the theorems that it rests on. -/
theorem areEquivalent_of_isIsotopic
    (hind : ∀ (D D' : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
      ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))
    (hsq : ∀ (D : PointedDiagram), D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hmodels : HasBandModels) {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface))
    (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' := by
  have I : IsoInputs :=
    { diffeomorphism := fun E E' e z he hE hz A A' => hind E E' e he hE A A' z hz
      meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ }
  exact (sameHat_of_isIsotopic I (stepInvariance_of_inputs
    { iso := I
      nonempty_data := fun M => MultiDiagram.nonempty_multiAnalyticData M
      square := hsq
      triangles := htri
      models := hmodels }) hz hD hD' h).equiv data data'

end FloerAnalysis.Isotopy
