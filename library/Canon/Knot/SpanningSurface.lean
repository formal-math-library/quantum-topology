/-
Spanning surfaces of links, orientable or not, and their push-ins into the 4-ball.
-/
import Canon.Knot.Seifert
import Canon.Knot.Stereographic
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spanning surfaces

A spanning surface of a link is a compact surface bounded by the link, without closed components.
Unlike a Seifert surface it need not be orientable: a Möbius band spans its boundary knot.  A spanning
surface in the 3-sphere becomes a properly embedded surface in the 4-ball when its interior is
pushed off the boundary sphere.

## Main definitions

* `Knot.Link.IsSpanningSurface L F`: the set `F` is a spanning surface of the link `L`.
* `Knot.Link.IsPushedIn L F F'`: the subset `F'` of the closed 4-ball is obtained from the
  spanning surface `F` of the link `L` in `ℝ³` by pushing its interior radially into the ball.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The subset `F` of the 3-manifold `M` is a **spanning surface** of the link `L`: a compact
surface, smoothly embedded in `M`, whose boundary is the link, each of whose components has
non-empty boundary.  Near each of its points off the link `F` is a smooth surface without
boundary, and near each point of the link it is a smooth surface whose boundary curve is the
link.  The surface may be orientable or not.  So the spanning surfaces are the images of the
smoothly embedded compact surfaces with boundary, without closed components, whose boundary goes
onto the link: `Published.Links.SeifertSurface.isSpanningSurface_iff`.  The source's second form is
a surface, properly embedded in the exterior of a tube of the link, whose boundary meets each
meridian transversally in one point.  Each of these is the part outside the tube of a spanning
surface (`Knot.Tube.exists_isSpanningSurface_inter_exterior`), and outside every thin enough tube a
spanning surface has this form (`Knot.Link.IsSpanningSurface.eventually_isExteriorSurface`).

See more: kindred-geometric-flyping p.8; kindred-geometric-flyping p.4
Convention: only the link's carrier is used, not its direction; a component has non-empty boundary when it meets the link, so no closed surface spans a link, and the only spanning surface of the empty link is the empty one; connectedness of the surface is assumed separately where it is needed. -/
def Link.IsSpanningSurface (L : Link (𝓡 3) M n) (F : Set M) : Prop :=
  IsCompact F ∧ (∀ p ∈ F, (connectedComponentIn F p ∩ L.carrier).Nonempty) ∧
    (∀ p ∈ F \ L.carrier, IsSurfaceAt F p) ∧ ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p

/-- The subset `F'` of the closed unit ball of `ℝ⁴` is obtained from the surface `F` in
`ℝ³ ⊂ S³ = ∂B⁴` with boundary the link `L` by **pushing `F`, except for its boundary, into the interior of
the ball**, the boundary staying where it is.  The push is radial: there is a smooth depth
function `f` on `ℝ³` which is `0` on the link and strictly between `0` and `1` on the rest of
`F`, and `F'` consists of the points `(1 - f x) • stereoInv x`, `x ∈ F`.  The push is transverse
to the sphere: at a point of the link `f` has positive derivative in every direction pointing
into `F` that is not tangent to the link, so `F'` is properly embedded and meets the sphere
transversely in the image of `L`.  Every other push of the interior into the ball ends in a surface
isotopic to these: `Checks.PushedSurface.IsPush.exists_isotopy_isPushedIn`.

See more: kindred-geometric-flyping p.7
Convention: `ℝ³` lies in `S³` by the inverse stereographic projection `Knot.stereoInv`; pushes are along radii of the ball; any two of them are isotopic through pushes relative to the link, so the depth is harmless. -/
def Link.IsPushedIn (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (F' : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f ∧
    (∀ p ∈ L.carrier, f p = 0) ∧
    (∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1) ∧
    (∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w) ∧
    F' = (fun x => (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F

end Knot
