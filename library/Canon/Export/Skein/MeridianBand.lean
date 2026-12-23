import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Skein.FramedLink

/-!
# Adjoining a meridian to a framed link

Let `T` be a tube of a link in a 3-manifold.  A meridian of a component lying on its boundary
torus is the image of a circle `{θ} × S¹`; the torus frames it, so it is recorded as a band in
the torus around this circle.

## Main definition

* `Export.IsMeridianAdjoined T i L U`: the framed link `U` is `L` with such a meridian adjoined.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {K : Knot.Link (𝓡 3) M n}

/-- The framed link `U` of the complement of `K` is obtained from `L` by **adjoining a meridian of
the `i`-th component, framed by the boundary torus**: `L` misses the closed solid torus of the
tube `T` around that component, and `U` is the union of `L` with the band
`T ([θ - δ, θ + δ] × S¹)` of the boundary torus around a meridian circle `T ({θ} × S¹)`, for a
position `θ` along the component and a half-width `0 < δ < π`.  So the meridian lies near the
component and is disjoint from `L`.

See more: standard textbooks
Convention: the meridian is framed by the boundary torus; another framing would multiply skein classes by a power of -A^3. -/
def IsMeridianAdjoined (T : Knot.Tube K) (i : Fin n)
    (L U : Skein.FramedLink (𝓡 3) K.complement) : Prop :=
  ∃ θ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
    Disjoint (Subtype.val '' (L : Set K.complement))
      (T.toFun i '' (Set.univ ×ˢ closedBall (0 : ℂ) 1)) ∧
    Subtype.val '' (U : Set K.complement) = Subtype.val '' (L : Set K.complement) ∪
      T.toFun i '' (Set.Icc (θ - δ) (θ + δ) ×ˢ sphere (0 : ℂ) 1)

end Export
