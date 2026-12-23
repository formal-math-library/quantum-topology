/-
The paths of based data are tamed and joined.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# The paths of based data, for systems of orientations

The circles of a based diagram are smooth in the angle, the paths of its data are tamed and any
two of them are joined in the data, so systems for all tamed paths restrict to the data and
compare with its systems.

## Main results

* `FarFloer.Based.isTamedPath_of_isPath`: the paths are tamed.
* `FarFloer.Based.exists_joiningPath_of_isPath`: any two are joined.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {A : AnalyticData D}

/-- The circles of a based diagram are smooth in the angle. -/
theorem contMDiff_circle_angle {c : Circle → D.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
  hc.contMDiff.comp contMDiff_circleExp

/-- The paths of the data are tamed. -/
theorem isTamedPath_of_isPath
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
    D.isCurveFamily_upper (fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)) hVT hJ

/-- The paths of the data are joined in them. -/
theorem exists_joiningPath_of_isPath
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ {J | A.IsPath J}) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧
        K 1 = J₁ := by
  obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
    (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
    hK0 _ (by norm_num), hK1 _ (by norm_num)⟩

end FarFloer.Based

end
