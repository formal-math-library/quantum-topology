/-
Images of balls and surfaces under maps, and the unit 4-ball as an oriented manifold.
-/
import Canon.Lasagna.Filling

/-!
# Carrying lasagna fillings between manifolds

A smooth map between two oriented 4-manifolds carries a filling to a filling by composing the
parametrisations of the balls with it and by taking the image of the surface with orientation and
framing.  The unit ball of `ℝ⁴` is presented as a manifold with boundary together with its
inclusion, so that fillings of the 4-ball can be compared with lasagna diagrams.

## Main definitions

* `Lasagna.IsUnitBall o j`: `(W, o)` is the closed unit ball of `ℝ⁴`, with inclusion `j`.
* `Lasagna.IsImageUnder f b S b' S'`: `f` carries the balls `b` and surface `S` to `b'` and `S'`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The oriented manifold `(W, o)` is the standard 4-ball `B⁴`, the closed unit ball of `ℝ⁴` with
the orientation of `ℝ⁴`, and `j` is its inclusion: `W` is compact, and `j` is a smooth injective
map onto the closed unit ball whose differential at every point, boundary points included, is
bijective and carries `o` to the standard orientation.

See more: mww-invariants-4-manifolds p.28
Convention: `B⁴` is given by its inclusion into `ℝ⁴`; the closed ball needs charts in a half-space, which any compact manifold with such an inclusion has. -/
def IsUnitBall (o : Manifold.Orientation I W) (j : W → EuclideanSpace ℝ (Fin 4)) : Prop :=
  CompactSpace W ∧ ContMDiff I (𝓡 4) ∞ j ∧ Function.Injective j ∧
    Set.range j = closedBall 0 1 ∧ o.Preserves (Manifold.Orientation.euclidean 4) j

variable [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] {o : Manifold.Orientation I W}
  {o' : Manifold.Orientation I' W'} {ι : Type}

/-- The balls `b'` and the surface `S'` are the images of the balls `b` and the surface `S` under
the map `f`: on the closed unit ball the parametrisation of `b' i` is `f` after that of `b i`,
and `f` maps the points, the positive bases and the framing vectors of `S` onto those of `S'`.

See more: mww-invariants-4-manifolds p.27
Convention: parametrisations are composed, so the links on the input spheres and the labels stay the same; `f` may go between manifolds with different models. -/
def IsImageUnder (f : W → W') (b : ι → Ball o) (S : Surface I W) (b' : ι → Ball o')
    (S' : Surface I' W') : Prop :=
  (∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (b' i).toFun p = f ((b i).toFun p)) ∧
    f '' S.carrier = S'.carrier ∧
    Prod.map (tangentMap I I' f) (tangentMap I I' f) '' S.frames = S'.frames ∧
    tangentMap I I' f '' S.normal = S'.normal

end Lasagna

end
