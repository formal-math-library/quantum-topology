/-
The standard surface of genus g as an object of the bordism category, with its half turn.
-/
import Canon.Bordism.InducedMap
import Canon.Lemmas.Topology.TorusChain.HalfTurn

/-!
# The standard surfaces as objects of the bordism category

The chain of tori of genus `g` with the orientation of the angles, and its half turn about the
vertical axis through the middle of the row.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface

/-- The surface `Σ_g` as an object of the bordism category: the chain of tori with the
orientation in which (first angle, second angle) is positive. -/
def bordismObj (g : ℕ) : BordismB.ClosedOrientedManifold 2 where
  carrier := ChainSpace g
  orientation := TorusChain.chartOrientation g

/-- The rotation of `Σ_g` by half a turn about the vertical axis through the middle of the row
of tori: in angles it carries `(z, w)` on piece `k` to `(-z, w)` on the piece opposite to it. -/
def halfTurn (g : ℕ) : (bordismObj g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (bordismObj g).carrier :=
  TorusChain.HalfTurn.turnDiffeo g

/-- The rotation preserves the orientation. -/
theorem preserves_halfTurn (g : ℕ) :
    (bordismObj g).orientation.Preserves (bordismObj g).orientation (halfTurn g) :=
  TorusChain.HalfTurn.preservesAt_turnMap

end StandardSurface
