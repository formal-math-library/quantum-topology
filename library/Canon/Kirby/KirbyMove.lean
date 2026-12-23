/-
The two moves of the Kirby calculus as one relation between framed links.
-/
import Canon.Kirby.Moves

/-!
# The Kirby moves on a framed link

A Kirby move on a framed link in the 3-sphere, whose components carry integer framings, is a
transformation of one of two kinds.  A blow-up adds an unknotted component with framing `±1`
that is unlinked from the other components, and a blow-down deletes such a component.  A band
move, or handle slide, replaces a component `L_i` by its band sum with a parallel copy of
another component `L_j`, pushed off along the framing of `L_j`; the new component gets the
framing `n_i + n_j + 2 lk(L_i, L_j)` and everything else is kept.

## Main definition

* `KirbyCalculus.IsMove L L'`: the framed link `L'` arises from the framed link `L` by one
  transformation of one of these two kinds.
-/

open scoped Manifold ContDiff

namespace KirbyCalculus

variable {m n : ℕ}

/-- The framed link `L'` in the 3-sphere arises from the framed link `L` by a Kirby move, in the
sense of `Kirby.IsMove`, which has two kinds.

* Blow-up and blow-down: `L'` is `L` with one more component, or with one component less, and
  this component is an unknot with framing `1` or `-1` that is unlinked from the remaining
  components, whose positions and framings are the same in `L` and `L'`.
* Band move, or handle slide: for two different components `L_i` and `L_j` of `L`, oriented in
  some way, `L'` is `L` with `L_i` replaced by a band sum of `L_i` with the push-off of `L_j`
  along its framing, the band meeting the link and the push-off in its two end arcs only and
  respecting the orientations; the new component has the framing `n_i + n_j + 2 lk(L_i, L_j)`,
  and the other components and their framings are kept.

See more: lyubashenko-invariants-mcg p.52
See more: lyubashenko-invariants-mcg p.52
Convention: the relation is stated between two framed links with `m` and `n` components, the first kind changing the number of components by one and the second keeping it; an isotopy of the link is not a move. -/
def IsMove (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  Kirby.IsMove L L'

end KirbyCalculus
