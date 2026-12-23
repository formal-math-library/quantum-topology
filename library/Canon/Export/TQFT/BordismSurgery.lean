/-
Surgery on a bordism of surfaces along framed solid tori in its interior, relative to the boundary.
-/
import Canon.Bordism.Basic
import Canon.Clasper.FramedSurgery

/-!
# Surgery on a bordism relative to its boundary

A bordism of closed oriented surfaces is a compact oriented 3-manifold with collars of its two
ends.  Surgery along a framed link in the interior of such a bordism changes nothing near the
boundary, so its result is again a bordism between the same surfaces.

## Main definitions

* `Export.IsSurgeryRelBoundary W W' κ f ν`: the map `f` and the new solid tori `ν` present the
  bordism `W'` as the result of surgery on the bordism `W` along the framed solid tori `κ` in the
  interior of `W`, relative to the boundary.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {M N : BordismB.ClosedOrientedManifold 2}

/-- The bordism `W'` from the surface `M` to the surface `N` is the result of **surgery relative
to the boundary** on the bordism `W` along the framed link given by the solid tori `κ x`, presented
by the map `f : W → W'` and the new solid tori `ν x`.

The map `f` and the solid tori present the manifold of `W'` as the result of surgery on the
manifold of `W` along `κ`, in the sense of `Clasper.IsFramedSurgery`: the cores are removed and
solid tori are glued back whose meridian discs are bounded by the parallels of the `κ x`.  The
link, the cores of the solid tori, lies in the interior of `W`; then so do the open solid tori
around it, and the new solid tori lie in the interior of `W'`, these being open embeddings of
manifolds without boundary.  The identifications of the boundaries with `M` and `N` are kept: for some `ε > 0`, the map
`f` carries the point `(t, y)` of each collar of `W` to the point `(t, y)` of the collar of the
same end of `W'` whenever `t < ε`.

See more: standard textbooks
Convention: framed links are given by their solid tori, with the framing of the parallels, so the surgeries are integral; a relation, since the result is determined only up to a diffeomorphism relative to the boundary; keeping the boundary is asked of the collars near the boundary, as in `BordismB.Equiv`. -/
structure IsSurgeryRelBoundary (W W' : BordismB M N) {ι : Type*}
    (κ : ι → ℝ × ℂ → W.carrier) (f : W.carrier → W'.carrier) (ν : ι → ℝ × ℂ → W'.carrier) :
    Prop where
  /-- The maps present the result of surgery along the framed solid tori. -/
  isFramedSurgery : Clasper.IsFramedSurgery W.orientation κ W'.orientation f ν
  /-- The framed link lies in the interior. -/
  core_interior : ∀ x (t : ℝ), κ x (t, 0) ∈ (𝓡∂ (2 + 1)).interior W.carrier
  /-- The incoming collar is kept near the boundary. -/
  map_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
    f (W.inCollar q) = W'.inCollar q
  /-- The outgoing collar is kept near the boundary. -/
  map_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε →
    f (W.outCollar q) = W'.outCollar q

end Export
