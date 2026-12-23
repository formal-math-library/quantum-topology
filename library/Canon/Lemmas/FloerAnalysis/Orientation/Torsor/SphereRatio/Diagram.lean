/-
Discs with constant boundary of a diagram with analytic data.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# Two systems of a diagram over a disc with constant boundary

The constant path at the complex structure is nearly symmetric and the tori of a diagram are
framed, so two systems of orientations of the diagram agree over the class of a disc that is
constant on the boundary circle.

## Main results

* `FloerAnalysis.Orientation.hasSignRatio_one_of_analyticDiagram`: the ratio is one.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **Two systems of a diagram agree over a disc with constant boundary.** -/
theorem hasSignRatio_one_of_analyticDiagram (hg : 0 < D.genus) (or or₂ : D.Orientations)
    {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    (hφ : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct))
      (h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) x u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x) :
    HasSignRatio or or₂ φ 1 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have := NeZero.mk hd.ne'
  have : CompactSpace D.SymProduct := compactSpace_symmetricProduct (AnalyticBridge.pointed D hd)
  obtain ⟨F, -⟩ := exists_framedTori_of_analyticDiagram D
  exact hasSignRatio_one_of_const F (AnalyticBridge.data D hd).isPath_complexStructurePath
    (fun _ _ _ => rfl) hφ (exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ)

end FloerAnalysis.Orientation
