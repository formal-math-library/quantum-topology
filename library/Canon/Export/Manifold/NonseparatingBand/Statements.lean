/-
Nonseparating simple closed curves on closed surfaces.
-/
import Canon.Surface.Basic
import Canon.Surface.Curve
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Nonseparating bands

The statement that a closed orientable surface which is not simply connected contains an embedded
open band about a simple closed curve which does not separate it.
-/

namespace Export.Manifold

/-- Let `S` be a compact connected orientable surface without boundary which is not simply
connected.  There is an open embedding of `S¹ × (-1, 1)` into `S` whose core `S¹ × {0}` is a
simple closed curve with connected complement; and `S` has positive genus.

Catalogue: qt-thm-w-export-closedorientedmanifold-exists-nonseparating-band -/
theorem exists_nonseparating_band {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    (hsc : ¬ SimplyConnectedSpace S) :
    (∃ e : Circle × Set.Ioo (-1 : ℝ) 1 → S, Topology.IsOpenEmbedding e ∧
      Surface.IsSimpleClosedCurve
        (Set.range fun z : Circle => e (z, ⟨0, neg_one_lt_zero, one_pos⟩)) ∧
      IsConnected (Set.range fun z : Circle => e (z, ⟨0, neg_one_lt_zero, one_pos⟩))ᶜ) ∧
    ∃ g : ℕ, 1 ≤ g ∧ Surface.IsOfType S g 0 0 := sorry

end Export.Manifold
