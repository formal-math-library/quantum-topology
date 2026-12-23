import Canon.Export.Manifold.BordismFundamentalChain.Statements
import Canon.Lemmas.Bordism.FundamentalCycle

/-!
# A fundamental chain with prescribed boundary: proof

The exact sequence of the pair corrects a relative fundamental cycle by a boundary.
-/

namespace Export.Manifold

/-- A three-dimensional bordism has a chain which represents its fundamental class relative to
the boundary and has given fundamental cycles of the two ends as its boundary.

Route: `BordismB.exists_isFundamentalCycle_boundary_eq`, from the relative fundamental class and
its boundary class in the exact sequence of the pair. -/
theorem exists_isFundamentalCycle_boundary_eq_proved (X Y : BordismB.ClosedOrientedManifold 2)
    (W : BordismB X Y) (zX : BordismB.FundamentalCycle X) (zY : BordismB.FundamentalCycle Y) :
    Nonempty (BordismB.FundamentalChain W zX zY) := by
  obtain ⟨w, hw, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq zX.isFundamentalCycle zY.isFundamentalCycle
  exact ⟨{ chain := w, boundary_eq := hb, isFundamentalCycle := hw }⟩

end Export.Manifold
