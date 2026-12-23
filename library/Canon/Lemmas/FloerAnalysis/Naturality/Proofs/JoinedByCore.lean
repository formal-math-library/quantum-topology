/-
Any two vertices of a based manifold reach one another when moves of stages give edges.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesJoined
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.JoinedByStages

/-!
# Vertices reach one another

The stages of two vertices of positive genus have their basepoints at that of the manifold, so
based connectedness of stages, for the property of being strongly admissible, joins them.

## Main results

* `FloerAnalysis.HasStageEdges.isReachable`: any two vertices reach one another.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HasStageEdges

open MOV

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Any two vertices reach one another** when moves of stages are followed by edges. -/
theorem isReachable (H : HasStageEdges X f s) (n n' : FloerVertex X f s) : n.IsReachable n' := by
  refine H.isReachable_of_joins (fun k k' hg hg' => ?_) n n'
  exact Stage.IsInvariant.exists_joinedAtPoint (M := X.toClosed)
    (D := AnalyticBridge.pointed k.diagram (by omega))
    (D' := AnalyticBridge.pointed k'.diagram (by omega)) (ι := k.diagram.inclusion)
    (ι' := k'.diagram.inclusion) (w := X.basepoint) (H₁ := k.diagram.lowerBody)
    (H₂ := k.diagram.upperBody) (H₁' := k'.diagram.lowerBody) (H₂' := k'.diagram.upperBody)
    (Stage.isInvariant_isStronglyAdmissibleFor (M := X.toClosed) X.orientation s) rfl
    k.diagram.isDiagram rfl k'.diagram.isDiagram (fun _ => k.inclusion_basepoint)
    fun _ => k'.inclusion_basepoint

end FloerAnalysis.HasStageEdges

end
