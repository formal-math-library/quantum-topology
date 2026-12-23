/-
The step along one cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftAssembly
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftNew
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftSign
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.DrawnRegion
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlacing

/-!
# Every stage can be cut

A stage and a cut have a developed triangulation placed above a band along the rim, oriented in
step with the cut.  The new faces of its cut region are drawn on the lifted surfaces with the left
sides of the corner sign, so the children of the tree of pieces are stages.

## Main results

* `Manifold3.Pattern.cutStep`: **the step along one cut**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

/-- **The step along one cut**: every stage can be cut. -/
theorem cutStep : CutStep := by
  refine cutStep_of_developed ?_
  intro X X' W _ _ _ _ _ _ _ _ _ _ _ _ _ m m' hX _ _ c p hp w₀ G _ _ F _ D st ι _ _ L e₀ R T
    _ _ _ _ _ _ O hO _ hleftT _ τ S Pos _ b next hb hrim hrv hbd A or ideal
    hsparse hideal hfree positive hpos hpos_act R' hcell τ' hτ' hleft htied
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  let P := A.placing hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hfree hcell
  exact ⟨P, fun v => P.isLeftSign_of_new hX (fun _ _ => Iff.rfl) hcell hτ' hleft v
    (or.isLeftSignAt_of_isRight_ne hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      hO hleftT hcell τ' v (P.cell_region v))
    (or.isLeftSignAt_of_isRight w₀ hleftT hrim hrv hbd hX ideal hsparse hideal hO v τ' hcell
      htied (P.cell_region v))⟩

end Manifold3.Pattern

end
