/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerApplications.Based.CONT.DataChange
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.FixedDiagram
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths

/-!
# Two regular paths of one diagram, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based.AnalyticData

open FloerAnalysis
open FloerAnalysis.AnalyticData

variable {D : BasedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Two paths regular for the hat complex give equivalent complexes.** -/
theorem areEquivalent_of_two_isHatRegular (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁)
    (hr₀ : D.IsHatRegular p J₀) (hr₁ : D.IsHatRegular p J₁) (z : Finset D.Surface) :
    AreHatEquivalent D J₀ z D J₁ z := by
  obtain ⟨K, h, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  exact (A.areEquivalent_of_isHatRegular hp hp' hD hr₀ hr₁ h hK
    (fun x y φ _ u hu => hreg x y φ u hu) z).1

end FarFloer.Based.AnalyticData
