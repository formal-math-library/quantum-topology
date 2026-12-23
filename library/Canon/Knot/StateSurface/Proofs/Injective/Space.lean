/-
All-A state surfaces less the link inject on fundamental groups.
-/
import Canon.Bridge.Proofs.Diagram.ConnectedCode
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Slope.InjectiveSlopes
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface.Proofs.DehnLabels
import Canon.Knot.StateSurface.Proofs.Injective.Pi1
import Canon.Knot.StateSurface.Proofs.SurfaceConnected

/-!
# All-`A` state surfaces of adequate diagrams in space

For a connected adequate code with crossings every all-`A` state surface, less the link, is
injective on fundamental groups in the complement of the link in space: Dehn labels of the faces of
a drawing give values of paths, faithful on the loops of the surface.

## Main results

* `SkeinStructure.StateSurface.injective_map_diff_carrier`
-/

noncomputable section

open scoped Manifold

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- An all-`A` state surface of a connected adequate code with crossings, less the link, is
injective on fundamental groups in the complement of the link. -/
theorem injective_map_diff_carrier (hD : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings ≠ 0) (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (y : ↥(F \ L.carrier)) : Function.Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥L.carrierᶜ)) y) := by
  have hA' := (Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA
  obtain ⟨V, ⟨d⟩⟩ := nonempty_drawing hD hF
  have hfree : ∀ i, ∃ x, V.comp x = i := exists_comp_eq_of_isConnected hc hn V
  obtain ⟨G, hG, R, κ, ι, hι, hface, hdehn, hκ, hedge, -⟩ :=
    exists_dehnLabels (Diagram.PD.toLinkDiagram_isPlanar P o) hA'
  obtain ⟨φ, hφ⟩ := V.exists_isFaceLabel (hc.toLinkDiagram o) R hface
  obtain ⟨Φ, hΦ⟩ := d.exists_pathValue hφ hdehn
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hD hc hF).1
  exact hΦ.injective_map_compl hφ hdehn hκ hedge hι hA' hfree y

end SkeinStructure.StateSurface

end
