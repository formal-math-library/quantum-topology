/-
A diagram with analytic data of positive genus as a pointed diagram with analytic data.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Pointed diagrams of diagrams with analytic data

A diagram with analytic data and at least one circle of each kind is a pointed diagram on its own
surface, with the same circles and basepoint, and its triple is analytic data of that pointed
diagram.  A property that holds for a generic path of these data holds for a generic path of the
diagram, the open set of structures being everything.

## Main results

* `FloerAnalysis.AnalyticBridge.pointed`, `FloerAnalysis.AnalyticBridge.data`.
* `FloerAnalysis.AnalyticBridge.holdsForGenericPath_of_data`.
* `FloerAnalysis.AnalyticBridge.isKnotDiagramOf_pointed`.
* `FloerAnalysis.AnalyticBridge.finite_generator`: finitely many generators, in every genus.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

/-- The pointed diagram on the surface of a diagram with analytic data. -/
abbrev pointed : PointedDiagram :=
  PointedDiagram.ofComplex (a := D.lower) (b := D.upper) (w' := fun _ : Fin 1 => D.basepoint)
    D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl

/-- The analytic data of the pointed diagram. -/
def data : AnalyticData (pointed D hd) where
  marked := D.marked
  nearDiagonal := D.nearDiagonal
  metric := D.metric
  isData := D.exists_isNearlySymmetric.elim fun _ h => h.1
  meetsEveryRegion := D.meetsEveryRegion
  disjoint_closure := D.disjoint_closure
  w_mem _ := D.basepoint_mem_marked

/-- A property of generic paths of the data holds for a generic path of the diagram. -/
theorem holdsForGenericPath_of_data {P : D.StructurePath → Prop}
    (h : (data D hd).HoldsForGenericPath P) : D.HoldsForGenericPath P := by
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  rw [inter_univ]
  exact h

/-- With its second basepoint the pointed diagram is a diagram of the same knot. -/
theorem isKnotDiagramOf_pointed {z : D.Surface} {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    (pointed D hd).IsKnotDiagramOf o (fun _ => z) K :=
  ⟨D.lowerBody, D.upperBody, D.inclusion, D.isDiagram, hK⟩

/-- A diagram with analytic data has finitely many generators. -/
theorem finite_generator : Finite D.Generator := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact Set.finite_coe_iff.2 (finite_generators ha hb hab)

end FloerAnalysis.AnalyticBridge
