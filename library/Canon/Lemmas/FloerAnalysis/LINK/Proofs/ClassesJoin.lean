/-
Generators of a diagram of a simply connected manifold are joined by classes of discs.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.DiagramSpan

/-!
# Classes between the generators, for any number of basepoints

The circles of a diagram of a simply connected three-manifold span the windings of the loops of
its surface, whatever the number of basepoints.  So any two generators are joined by a class of
Whitney discs, which has a domain and a Maslov index.

## Main results

* `FloerAnalysis.Link.exists_class_of_isDiagramOf`: the classes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- **Generators are joined**: on a diagram of a simply connected three-manifold, with any number
of basepoints, a class of discs joins any two generators. -/
theorem exists_class_of_isDiagramOf {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} (hD : D.IsDiagramOf o)
    (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (μ : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  obtain ⟨φ, f, -, hf, -⟩ :=
    PointedDiagram.exists_isDomain_of_span (PointedDiagram.IsDiagramOf.degree_eq_sum hD) x y
  obtain ⟨μ, hμ, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1
  exact ⟨φ, f, μ, hf, hμ⟩

end FloerAnalysis.Link
