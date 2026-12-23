/-
Glueing data with the two points exchanged.
-/
import Canon.Bordism.MarkedGlueing

/-!
# Exchanged glueing data

A surface glued at the points `(p, q)` is also glued at `(q, p)`, by the inverse glueing map.

## Main definition

* `FurtherNotions.IsExchangedGlueing`: glueing data with the two points exchanged.
-/

open BordismB
open scoped Manifold

namespace FurtherNotions

/-- The glueing data `G'` at `(q, p)` are the glueing data `G` at `(p, q)` **with the two points
exchanged**: the glueing map of `G'` is the inverse of that of `G`, the seams agree through it,
and the collapses agree off the seam. -/
def IsExchangedGlueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
    (G : S.Glueing p q c S') (G' : S.Glueing q p c' S') : Prop :=
  Function.LeftInverse c' c ∧ (∀ u, G'.seam (c u) = G.seam u) ∧
    ∀ y ∉ Set.range G.seam, G'.collapse y = G.collapse y

end FurtherNotions
