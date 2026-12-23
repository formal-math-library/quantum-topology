/-
Seifert surfaces of links in 3-manifolds.
-/
import Canon.Knot.Seifert

/-!
# Seifert surfaces of links

A Seifert surface of a link `L` in a 3-manifold `M` is a compact orientable surface in `M`, with
no closed component, whose boundary is `L`.  It need not be connected: the two boundary circles
of an annulus form a link with a connected Seifert surface, and the trivial link with two
components has a Seifert surface made of two disjoint discs.

## Main definition

* `Knot.Link.IsSeifertSurface L F`: the subset `F` of `M` is a Seifert surface of the link `L`.

The surface is a subset `F` of `M`, as in `Knot.IsSeifertSurface`, which is the case of a knot and
a connected surface: that `F` is a smooth surface with boundary the link is said with the charts
of `M` (`Knot.IsSurfaceAt`, `Knot.IsSurfaceWithEdgeAt`), and that a connected component of `F` is
a compact orientable surface with boundary is the topological statement `Surface.IsOfType`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The subset `F` of the 3-manifold `M` is a **Seifert surface** of the link `L`: a compact
orientable surface, smoothly embedded in `M`, none of whose connected components is a closed
surface, and whose boundary is the image of `L`.  In detail: `F` is compact; near every point of
`F` off the link, `F` is a smooth surface without boundary (`Knot.IsSurfaceAt`); near every point
of the link, `F` is a smooth surface whose boundary curve is the link
(`Knot.IsSurfaceWithEdgeAt`), which puts the link inside `F`; and every connected component of
`F`, with the subspace topology, is a connected orientable surface of some genus with at least
one boundary circle and no puncture (`Surface.IsOfType`).  The surface need not be connected, and
neither the surface nor its boundary carries an orientation.

See more: lackenby-certification-knottedness p.1
See more: lackenby-certification-knottedness p.2
Convention: the link is a finite family of smoothly embedded circles with pairwise disjoint images, of which only the union of the images is used; the ambient space is any manifold modelled on `ℝ³`. -/
def Link.IsSeifertSurface (L : Link (𝓡 3) M n) (F : Set M) : Prop :=
  IsCompact F ∧
    (∀ p ∈ F \ L.carrier, IsSurfaceAt F p) ∧
      (∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) ∧
        ∀ p ∈ F, ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponentIn F p) g b 0

end Knot
