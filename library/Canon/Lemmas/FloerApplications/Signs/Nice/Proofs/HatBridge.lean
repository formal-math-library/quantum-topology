/-
Lemmas only: pointed diagrams as based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Pointed diagrams as based diagrams

A pointed diagram without its count of circles is a based diagram, with the same data.  With no
further points its blocked classes are the hat classes of the based diagram.

## Main definitions and results

* `FarFloer.Signs.toBasedDiagram`, `FarFloer.Signs.toBasedData`: the based diagram and its data.
* `FarFloer.Signs.isBlockedClass_empty_iff`: the classes.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The based diagram of a pointed diagram, without the count of circles. -/
@[reducible] def toBasedDiagram (D : PointedDiagram) : Based.BasedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := D.lower
  upper := D.upper
  w := D.w
  lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
  lower_disjoint := D.lower_disjoint
  upper_disjoint := D.upper_disjoint
  transverse := D.transverse
  w_injective := D.w_injective
  w_notMem := D.w_notMem
  lower_component := D.lower_component
  upper_component := D.upper_component

variable {D : PointedDiagram}

/-- The same data, on the based diagram. -/
@[reducible] def toBasedData (A : AnalyticData D) : Based.AnalyticData (toBasedDiagram D) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.isData
  meetsEveryRegion := A.meetsEveryRegion
  disjoint_closure := A.disjoint_closure
  w_mem := A.w_mem

/-- With no further points a blocked class is a hat class. -/
theorem isBlockedClass_empty_iff (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    IsBlockedClass D ∅ x y φ ↔ Based.IsHatClass (toBasedDiagram D) x y φ := by
  obtain ⟨μ, hμ, huniq⟩ := TR.existsUnique_isMaslovIndex φ
  refine ⟨fun h => ⟨fun ν => ⟨h.1 ν, fun hν => ?_⟩, h.2.1⟩, fun h =>
    ⟨fun ν => (h.1 ν).1, h.2, fun p hp => absurd hp (Finset.notMem_empty p)⟩⟩
  subst hν
  exact h.1 μ hμ ▸ hμ

end FarFloer.Signs

end
