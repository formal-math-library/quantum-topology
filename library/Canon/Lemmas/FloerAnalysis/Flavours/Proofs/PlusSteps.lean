/-
The single moves of the plus homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDiffeomorphism
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusHandleslide
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusModelInvariance
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusMoves
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusStabilisation
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The steps of the plus homology

The models of short steps and of slides exist as the linearised equation of a triangle is
Fredholm with the index of the class, the triangles of every multiplicity have their ends and the
facts on triangles hold.  So isotopies and handleslides keep the plus homology, and with them the
long necks of the models give the stabilisations.

## Main results

* `FloerAnalysis.FlavourLevels.plusStepInputs`: the single moves.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- **The single moves of the plus homology.** -/
theorem plusStepInputs : PlusStepInputs := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) := fun _ Δ _ _ _ h₁ h₂ h₃ =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1
  have hdiffeomorphism := fun D D' e hk hD he =>
    arePlusEquivalent_of_diffeomorphism D D' e hk hD he
  have htri := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface) =>
    Δ.holdsForGenericPaths_triangleFacts (z := u)
  have hends := hasLevelEnds
  have hslide : ∀ D D' : PointedDiagram, D.k = 1 → D.IsAdmissible → D'.IsAdmissible →
      D.IsHandleslide ∅ D' ∅ → ArePlusEquivalent D D' := fun D D' hk hD hD' h =>
    arePlusEquivalent_of_isHandleslide htri
      (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
        Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
      (fun E E' z z' e hz _ _ hw hez hl hu =>
        HS.exists_slideQuadrupleModel hp hp' hfred (fun F F' y y' hy hF hF' g B B' =>
          Isotopy.areEquivalent_of_isIsotopic areEquivalentForGenericPaths_of_offCurves
            MinusMoves.holdsForGenericPath_hatSquare htri
            (Isotopy.hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g B B')
          e hz hw hez hl hu)
      hends hk hD hD' h
  refine ⟨hdiffeomorphism, fun D D' hk hD hD' h => ?_, hslide, fun D D' hk hD _ h =>
    arePlusEquivalent_of_isStabilisation hk hD arePlusEquivalent_of_diffeomorphism hslide
      hasPlusModelInvariance h⟩
  exact arePlusEquivalent_of_isIsotopic htri
    (fun D z Q G r φ η₀ hr _ hη₀ hφ hz h =>
      Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G r φ η₀ hr hη₀ hφ hz h)
    hends hk hD hD' h

end FloerAnalysis.FlavourLevels
