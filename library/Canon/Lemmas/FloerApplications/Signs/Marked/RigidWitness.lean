/-
The further points of a rigid diagram as a witness of admissibility.
-/
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts

/-!
# Rigid diagrams have circle witnesses

The further points of a rigid diagram lie off the circles and, with any cuts along the circles,
witness that no periodic domain is non-negative.

## Main results

* `FarFloer.Signs.isCircleWitness_of_isRigid`: the witness.
-/

open Set FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The further points of a rigid diagram witness that it is admissible. -/
theorem isCircleWitness_of_isRigid {D : PointedDiagram} {z : Finset D.Surface}
    (h : IsRigid D z) : IsCircleWitness (range D.w) (z : Set D.Surface) D.lower D.upper := by
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  refine ⟨Set.disjoint_left.2 ?_, F, G, congrArg range (funext hF), congrArg range (funext hG),
    h.isWitness (BP.union_eq_circleSet hF) (BP.union_eq_circleSet hG)⟩
  rintro x (⟨m, rfl⟩ | hx) hc
  exacts [D.w_notMem m hc, h.notMem_circleSet hx hc]

end FarFloer.Signs

end
