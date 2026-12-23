/-
The numbers from which the charts of a graph among stacked circles are built.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandHalf
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.HalfAtlas
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingPoint

/-!
# The data of the charts of a graph among stacked circles

For a layout of bands in slots and directions of the times, the scale `k` of the nodes, the speed
`c` of the times, the half breadth `ε` of the windows and the parameters `β` of the twists are
fitting when the speeds are small, the two ends of each band turn by half turns opposite to each
other, and the nodes stay short of the discs.

## Main definitions

* `GraphLink.bandFlip`: the twist of a band.
* `GraphLink.nodeMap`: the map of a node.
* `GraphLink.IsChartData`: fitting numbers.
-/

noncomputable section

open Set
open scoped Real

namespace Manifold3.GraphLink

variable {N d : ℕ}

/-- A band is turned over exactly when its two ends run against each other. -/
def bandFlip (Λ : SlotLayout d N) (fw : Fin d → Bool) (p : Fin N) : Bool :=
  decide (dirSign (fw (Λ.place (p, false)).1) * lineSign (Λ.place (p, false)).2 ≠
    dirSign (fw (Λ.place (p, true)).1) * lineSign (Λ.place (p, true)).2)

/-- The map of the node `v` into space. -/
def nodeMap (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c : ℝ) (β : Fin d × Fin 3 → ℝ) (v : Fin d) :
    ℝ × ℂ → Canon.UnknotTube.V :=
  nodeSpace (Λ.pos v) v (fw v) k c fun j => β (v, j)

/-- The numbers fit the layout and the directions. -/
structure IsChartData (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c ε : ℝ)
    (β : Fin d × Fin 3 → ℝ) : Prop where
  scale_pos : 0 < k
  scale_le : k ≤ 1 / 10
  window_le : ε ≤ 1 / 16
  scale_le_window : 6 * k ≤ ε
  speed_pos : 0 < c
  speed_le : c ≤ 1 / 4
  abs_twist_lt : ∀ a, |β a| < 1
  speed_lt : ∀ a : Fin d × Fin 3,
    |bandSpeed (β a) (bandRate d (fw a.1) k c a.2)| * (11 / 5) < π / 2
  twist_mate : ∀ p b, β (Λ.place (p, !b)) = -β (Λ.place (p, b))
  angle_mate : ∀ p b,
    Complex.exp (lineAngle (Λ.place (p, !b)).1 (fw (Λ.place (p, !b)).1) c (Λ.place (p, !b)).2 *
      Complex.I) =
      -(Complex.exp (lineAngle (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 *
        Complex.I) * Complex.exp ((-4 * Real.arctan (β (Λ.place (p, b))) : ℝ) * Complex.I))
  tube : ∀ j a b h, -3 ≤ a → |b| ≤ ε → |h| ≤ ε →
    (a ≤ 11 / 5 → slotMap (slotPoint j a b h) 1 < 0) ∧
      (a ≤ 10 / 3 → |c * (slotMap (slotPoint j a b h) 2 - 1 / 2)| < 1 / 2)
  node : ∀ p ∈ halfSet 0, (∀ j, slotX j p.2 < 51 / 20) →
    slotMap (nodePoint k p) 1 < 0 ∧ |c * (slotMap (nodePoint k p) 2 - 1 / 2)| < 1 / 2

end Manifold3.GraphLink
