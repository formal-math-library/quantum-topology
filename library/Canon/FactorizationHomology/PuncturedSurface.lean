/-
Punctured surfaces: compact oriented surfaces with finitely many points removed.
-/
import Canon.FactorizationHomology.SurfaceOperad

/-!
# Punctured surfaces

A punctured surface is a connected oriented surface of finite type that is not closed: it is
obtained from a compact connected oriented surface without boundary, of some genus, by removing
finitely many points, and at least one.

## Main definitions

* `FactorizationHomology.Surface.IsPunctured S`: the oriented surface `S` is a punctured
  surface.
-/

namespace FactorizationHomology

namespace Surface

universe u

/-- The oriented surface `S` is a **punctured surface**: a compact connected oriented surface
without boundary from which finitely many points, and at least one, have been removed.

That is, there are a compact connected oriented surface `N` without boundary, a nonempty finite
set `F` of points of `N`, and an embedding of `S` into `N` which preserves the orientations and
whose image is the complement of `F`.

See more: bzbj-integrating-quantum-groups p.49
Convention: the punctures are removed points, so that a punctured surface has no boundary and is not compact; the compact surface is connected, of any genus, and the number of punctures is any positive integer. -/
def IsPunctured (S : Surface.{u} false) : Prop :=
  ∃ (N : Surface.{u} false) (F : Finset N) (e : OrientedEmbedding S N),
    CompactSpace N ∧ ConnectedSpace N ∧ BoundarylessManifold N.corners N ∧ F.Nonempty ∧
      Set.range e.1 = (↑F : Set N)ᶜ

end Surface

end FactorizationHomology
