/-
The sphere with a puncture and no curves, as a bordered diagram.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.DiagramModels

/-!
# The model of genus zero

The sphere punctured at infinity is a bordered diagram for the pointed matched circle without
points, with the empty set as generator.

## Main definitions

* `BorderedFloer.DiagramModels.sphereDiagram`, `BorderedFloer.DiagramModels.sphereGenerator`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Canon.Models.RiemannSphereOnePoint

namespace BorderedFloer.DiagramModels

/-- The pointed matched circle without points. -/
def noPoints : PointedMatchedCircle 0 where
  matching p := p.elim0
  card_fiber i := i.elim0
  connected p := p.elim0

instance : IsEmpty (Fin (4 * 0)) :=
  ⟨fun i => i.elim0⟩

instance : IsEmpty (Fin (2 * 0)) :=
  ⟨fun i => i.elim0⟩

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The sphere with the puncture at infinity, without curves. -/
noncomputable abbrev sphereDiagram : AnalyticBorderedDiagram noPoints where
  Surface := OnePoint ℂ
  alphaCount := 0
  genus_spec := sphere_genus_zero
  puncture := OnePoint.infty
  endChart := discChart chartInfty
  endChart_spec := sphere_endChart_spec
  angle q := q.elim0
  angle_spec := ⟨fun q => q.elim0, fun q => q.elim0⟩
  beta j := j.elim0
  alpha i := i.elim0
  arc i := i.elim0
  circle_spec := ⟨fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  arc_spec := ⟨fun i => i.elim0, fun i => i.elim0⟩
  arc_rays i := i.elim0
  transverse := ⟨fun i => i.elim0, fun i => i.elim0⟩
  connected := by constructor <;> simp [isConnected_compl_infty]

/-- The generator of the sphere. -/
def sphereGenerator : sphereDiagram.Generator :=
  ⟨∅, empty_subset _, fun j => (Fin.elim0 (show Fin 0 from j) :),
    fun i => (Fin.elim0 (show Fin 0 from i) :), fun i => (Fin.elim0 (show Fin 0 from i) :)⟩

end BorderedFloer.DiagramModels
