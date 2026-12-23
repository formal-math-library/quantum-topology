/-
The second move of the Kirby calculus, the handle slide, as a relation between framed links.
-/
import Canon.Kirby.HandleSlide

/-!
# Kirby move II: the handle slide

The second Kirby move acts on a framed link in the 3-sphere with two different components `K₁`
and `K₂`, with framings `n₁` and `n₂`.  A parallel copy `K₂'` of `K₂` is pushed off along the
framing, so that `lk(K₂', K₂) = n₂`, a band joins `K₁` to `K₂'`, and `K₁` is replaced by the
band sum of `K₁` and `K₂'` along this band.  All other components, `K₂` among them, stay where
they are and keep their framings.  The new component has the framing `n₁ + n₂ + 2 lk(K₁, K₂)`
if the band respects the orientations of both knots (handle addition) and
`n₁ + n₂ - 2 lk(K₁, K₂)` if it respects the orientation of `K₁` and the opposite orientation of
`K₂` (handle subtraction).

## Main definition

* `KirbyCalculus.IsSecondMove L L'`: the framed link `L'` arises from the framed link `L` by a
  handle slide.
-/

open scoped Manifold ContDiff

namespace KirbyCalculus

variable {m n : ℕ}

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by the second Kirby
move, the handle slide, in the sense of `Kirby.IsHandleSlide`.  For two different components
`K₁` and `K₂` of `L`, with framings `n₁` and `n₂` and oriented in some way, the link `L'` is `L`
with `K₁` replaced by a band sum of `K₁` with a parallel copy `K₂'` of `K₂` pushed off along the
framing, `lk(K₂', K₂) = n₂`.  The band meets the link and `K₂'` in its two end arcs only, one
on `K₁` and one on `K₂'`, and the band sum runs along both knots in their directions.  Every
other component, `K₂` included, keeps its position and its framing, and the new component has
the framing `n₁ + n₂ + 2 lk(K₁, K₂)` for the orientations chosen.  Handle subtraction, with the
framing `n₁ + n₂ - 2 lk(K₁, K₂)`, is the case in which `K₂` is taken with the opposite
orientation, which changes the sign of the linking number.

See more: le-murakami-ohtsuki p.11
See more: le-murakami-ohtsuki p.11
Convention: as for `Kirby.IsHandleSlide`: the two components are oriented so that the band sum respects both orientations, which absorbs the sign in `n₁ + n₂ ± 2 lk(K₁, K₂)`; the push-off lies on the boundary of a tube around `K₂` and the band stays outside the open solid torus of this tube; the new link may carry any labelling of its components. -/
def IsSecondMove
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  Kirby.IsHandleSlide L L'

end KirbyCalculus
