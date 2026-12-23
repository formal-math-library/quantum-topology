/-
Systems of orientations of Heegaard diagrams given by the coordinate fields of the circles.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram

/-!
# Coordinate systems of orientations of Heegaard diagrams

## Main definition and result

* `FarFloer.Signs.IsCoordinateOrientation or`: the system `or` is that of coordinate frames of the
  two tori.
* `FarFloer.Signs.exists_isCoordinateOrientation`: there are such systems.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A system of orientations of a diagram is a *coordinate system*: up to signs at the generators it
is that of coordinate frames of the two tori. -/
def IsCoordinateOrientation {D : AnalyticDiagram o} (or : D.Orientations) : Prop :=
  ∃ os : CoherentOrientation {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
    IsCoordinateSystem os ∧ restrictPaths os (fun _ h => D.isTamedPath h) = or

/-- **Every diagram has a coordinate system of orientations.** -/
theorem exists_isCoordinateOrientation (D : AnalyticDiagram o) :
    ∃ or : D.Orientations, IsCoordinateOrientation or := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have smooth (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c k)) (k) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) :=
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl) (hc k)).1
  obtain ⟨f, hf, P, hP⟩ := FloerTheory.RectangleSigns.exists_coordinateFrames (C := ![D.lower, D.upper])
    (fun i => by fin_cases i; exacts [ha, hb])
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact hab)
    (fun i => by
      fin_cases i
      exacts [smooth _ D.isDiagram.lower_isSmoothEmbedding,
        smooth _ D.isDiagram.upper_isSmoothEmbedding])
    fun i j l h h' => by omega
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion (D.genus + 1 - 1)
  obtain ⟨hF, h0, h1⟩ := hP 0 1 (by decide)
  exact ⟨_, _, isCoordinateSystem_orientationOfSigns hs hins hF (h0 ▸ hf 0) (h1 ▸ hf 1), rfl⟩

end FarFloer.Signs

end
