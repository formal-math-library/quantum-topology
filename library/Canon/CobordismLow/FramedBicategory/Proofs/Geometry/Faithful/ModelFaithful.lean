/-
Evaluation of the free fully dual pair in the framed model is an equivalence.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ForestsExhaust
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.FreePastings
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.FullRotation
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ModelInjective

/-!
# The framed model of the free fully dual pair

In the charts of the free pair every cell from circles to the unit is the value of a forest once the
pastings are composites of circle operations. So, given this and the laws of full rotation and of
handles, evaluation in the framed model is an equivalence.

## Main results

* `CobordismLow.FramedModel.isEquivalence_evalHomomorphism_of_pastings`: the equivalence.
* `CobordismLow.FramedModel.isEquivalence_evalHomomorphism_of_shuffles`: the equivalence, the law
  of full rotation and the pastings deduced from coloured pastings acting by shuffles.
-/

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace CobordismLow.FramedModel

open FreeFramed (universalData)

/-- If the laws of full rotation and of handles hold and pastings between chains are composites of
circle operations, evaluation in the model is an equivalence. -/
theorem isEquivalence_evalHomomorphism_of_pastings
    (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
    (turn)
    (hC : FreeFramed.PastingsGenerated (FreeFramed.freeFrobenius full turn)
      FreeFramed.twistPowers FreeFramed.twistChartRight FreeFramed.twistChartLeft
      FreeFramed.freeComparison) :
    (evalHomomorphism model).IsEquivalence :=
  isEquivalence_evalHomomorphism_of_forests full turn
    (FreeFramed.exists_forest_free full turn hC)

open FreeFramed SymmetricMonoidalComputad Canon.SymmetricMonoidalBicategory in
/-- If coloured pastings of sentences without coevaluations act on plain circles by shuffles and the
law of handles holds, evaluation in the model is an equivalence. -/
theorem isEquivalence_evalHomomorphism_of_shuffles
    (hC : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool) (g : Sentence (ColouredElbow ι) .unit .unit),
      IsCoevFree g → (sentenceColours g).Nodup → ∀ (k : ℕ) (θ : (colouredCusps ι).Paragraph
        (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k))),
        ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
            endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
          IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
            ((colourModel kind universalData).evalHom g ◁ σ.hom))
    (turn : ∀ a b : ℤ,
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
            universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
          universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
            universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
          universalData.circlePowers.mul universalData.adjLeft
            (show a + 1 + (1 - a) = 2 by ring) =
        universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
            universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
          universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
            universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
          universalData.circlePowers.mul universalData.adjLeft
            (show b + 1 + (1 - b) = 2 by ring)) :
    (evalHomomorphism model).IsEquivalence :=
  isEquivalence_evalHomomorphism_of_pastings (rotate_universalData_full hC) turn
    (pastingsGenerated _ turn hC)

end CobordismLow.FramedModel
