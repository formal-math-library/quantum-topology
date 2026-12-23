/-
Lemmas only: the frames of the tori of a pointed diagram and the scalings of a path.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit

/-!
# The frames of a pair

The tori of a pointed diagram carry frames that extend locally, and for a path of the data the
standard path and the scalings of the path are paths of the data, and the constant joining is
straight.  These are the inputs of the sign of a disc of the pair.

## Main results

* `FarFloer.Signs.exists_framing_of_pair`: the frames and the paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FloerAnalysis

noncomputable section

namespace FarFloer.Signs

/-- The tori of a pointed diagram have frames that extend locally, and the standard path and the
scalings of a path of the data are paths of the data. -/
theorem exists_framing_of_pair {D : PointedDiagram} (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    ∃ F : Orientation.FramedTori (d := D.d) (TR.lowerTorus D) (TR.upperTorus D),
      F.ExtendsLocally ∧
      A.IsPath (Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d)) ∧
      Continuation.IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) (fun _ => J) 0 ∧
      ∀ c ∈ Icc (0 : ℝ) 1, A.IsPath (Scaling.scaledPath (fun _ _ => c) J) := by
  have hs := fun c (hc : c ∈ Icc (0 : ℝ) 1) =>
    A.toNearlySymmetricData.isPath_scaledPath hJ hc
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  exact ⟨F, hF, Orientation.scaledPath_zero (d := D.d)
    (X := SymmetricProductSpace D.Surface D.d) J ▸ hs 0 (left_mem_Icc.2 zero_le_one),
    isStraightJoining_const A.toNearlySymmetricData hJ 0, hs⟩

end FarFloer.Signs

end
