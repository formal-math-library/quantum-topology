/-
The generators of a diagram of a link in the three-sphere are joined by classes of Whitney disks.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings

/-!
# Classes that join the generators of a diagram of a link

Any two generators of a diagram of a link in the three-sphere are joined by a class of Whitney disks
that has a Maslov index and a multiplicity at every basepoint.

## Main results

* `ComparisonTheorems.LinkGrading.exists_class_of_isDiagramOfLink`.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Link Set
open scoped Manifold

namespace ComparisonTheorems.LinkGrading

/-- **The generators are joined** by a class with a Maslov index and with multiplicities at the
basepoints. -/
theorem exists_class_of_isDiagramOfLink {k r : ℕ} {P : LinkPointed k}
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r} {comp : Fin k → Fin r}
    (hP : P.IsDiagramOfLink o L comp) (x y : P.D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
      (nw nz : Fin k → ℤ), IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ ∧
        (∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ (nw i)) ∧
        ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.z i) φ (nz i) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, f, μ, hf, hμ⟩ := exists_class_of_isDiagramOf hP.isDiagramOf x y
  exact ⟨φ, μ, fun i => f (P.w i), fun i => f (P.z i), hμ,
    fun i => (hf _ (P.w_mem_offCurves i) _).2 rfl, fun i => (hf _ (hP.z_mem_offCurves i) _).2 rfl⟩

end ComparisonTheorems.LinkGrading
