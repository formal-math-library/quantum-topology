/-
The surface with discs removed as a compact marked surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.RogerYang.Transfer.Push
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The body as a marked surface

For a compact surface the body left by the holes is a compact oriented surface with the punctures
as marked points on its boundary, so the diagrams of links of marked surfaces are available for
its tangles.

## Main definitions

* `Skein.RogerYang.Holes.markedSurface`: the marked surface.

## Main results

* `Skein.RogerYang.Holes.boundaryMarked_markedSurface`, `Skein.RogerYang.Holes.coe_marked`,
  `Skein.RogerYang.Holes.ofOther_orientation`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Holes

variable {Sbar : Type} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar] {V : Set Sbar} (H : Holes V)
  (o : Manifold.Orientation (𝓡 2) Sbar)

/-- The body with the punctures as marked points. -/
@[reducible]
def markedSurface : Canon.MarkedSurface where
  carrier := H.body
  compactSpace := isCompact_iff_compactSpace.1 H.isClosed_body.isCompact
  orientation := Manifold.Orientation.toOther (H.orientation o)
  marked := (show H.marks.Finite from
    H.finite.preimage Subtype.val_injective.injOn).toFinset

/-- Its marked points are the punctures. -/
theorem coe_marked : ((H.markedSurface o).marked : Set H.body) = H.marks :=
  Finite.coe_toFinset _

/-- Its marked points lie on its boundary. -/
theorem boundaryMarked_markedSurface : (H.markedSurface o).BoundaryMarked := fun _ hx =>
  H.marks_subset_boundary ((H.coe_marked o).subset hx)

/-- Its orientation is the one of the body. -/
theorem ofOther_orientation :
    Manifold.Orientation.ofOther (H.markedSurface o).orientation = H.orientation o :=
  Manifold.Orientation.ofOther_toOther _

end Skein.RogerYang.Holes
