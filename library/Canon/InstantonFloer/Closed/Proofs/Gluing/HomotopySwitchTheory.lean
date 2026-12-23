/-
The switch theory of interpolating data between admissible ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGluedPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.UniformFramings

/-!
# The switch theory of interpolating data

Irreducible critical points of admissible perturbations are non-degenerate, so the switch squares
of interpolating data between them glue with their relative signs, uniformly along curves of
paths, and the data have a switch theory.

## Main results

* `FarTopology.InstantonClosed.hasMovingSwitchTheory_homotopy`: the switch theory.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The switch theory of interpolating data** between admissible perturbations. -/
theorem hasMovingSwitchTheory_homotopy (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') :
    HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt :=
  hasMovingSwitchTheory_of_uniform H (fun A hA _ => hπ.2.1 A hA) (fun A hA _ => hπ'.2.1 A hA)
    (exists_uniform_operatorAt H (fun A hA _ => hπ.2.1 A hA) fun A hA _ => hπ'.2.1 A hA)

end FarTopology.InstantonClosed
