/-
Coherent systems of orientations of a diagram, chosen for each Spin^c structure.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FurtherTheory.SuturedGraded.Gluing
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# Coherent systems of orientations for each structure

A class of Whitney disks joins generators of one `Spin^c` structure.  So a coherent system of
orientations of a diagram is the same as one for each structure, of which only the signs between
its generators are read.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 3.11.

## Main results

* `HeegaardFloer.AnalyticDiagram.existsUnique_orientations_of_structures`
-/

open scoped Manifold ContDiff
open Set FloerAnalysis.SpinClass

namespace HeegaardFloer.AnalyticDiagram

/-- **One system for all structures.**  For coherent systems chosen for the `Spin^c` structures
there is exactly one that orients the classes between the generators of each structure as the system
chosen for it does. -/
theorem existsUnique_orientations_of_structures {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    (ors : Manifold.VectorFieldClass (𝓡 3) M → D.Orientations) :
    ∃! or : D.Orientations, ∀ s, ∀ ⦃x y : D.Generator⦄, x ∈ D.spinGenerators s →
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y,
        CoherentOrientation.sign or φ = CoherentOrientation.sign (ors s) φ := by
  choose c hc using fun x => (existsUnique_mem_spinGenerators D x).exists
  have hcs {x s} (h : x ∈ D.spinGenerators s) : c x = s :=
    (existsUnique_mem_spinGenerators D x).unique (hc x) h
  refine ⟨FurtherTheory.SuturedGraded.glueSystems c (fun x y φ =>
    eq_of_mem_spinGenerators_of_whitneyClass D (hc x) (hc y) φ) ors,
    fun s x _ hx _ => hcs hx ▸ rfl, fun or h => ?_⟩
  obtain ⟨σ, _⟩ := or
  congr
  funext x y φ
  exact h _ (hc x) φ

end HeegaardFloer.AnalyticDiagram
