/-
Framed links whose components are coloured by polynomials.
-/
import Canon.Skein.Threading

/-!
# Coloured framed links

The Kauffman bracket skein module of a solid torus is the ring of polynomials in one variable, the
`j`-th power standing for `j` parallel copies of the core.  A colour of a component of a framed
link is thus a polynomial, and a coloured framed link gives an element of the skein module of the
ambient manifold.  `Skein.thread` is the case of one colour for all components and
`Skein.coloredKnot` the case of a knot coloured by a Chebyshev polynomial.

## Main definitions

* `Export.IsBandParametrisation L b`: the maps `b i` parametrise the components of the framed
  link `L`.
* `Export.colouredLink o A P b`: the framed link swept out by the bands `b`, its `i`-th component
  coloured by `P i`, as an element of the skein module.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The maps `b i : ℝ × ℝ → M`, `i : Fin n`, **parametrise the components** of the framed link
`L`: each is smooth with period `1` in the first variable and immerses the strip `ℝ × [-1, 1]`
as a closed annulus in the interior of `M`, these annuli are embedded and pairwise disjoint, and
their union is `L`.  So `L` has `n` components, and `b i` fixes a numbering and, in each, a
centre line.

See more: frohman-gelca-torus p.2
Convention: a component is an annulus parametrised by a strip, as in `Skein.FramedLink`; the numbering and the directions of the centre lines are part of the parametrisation. -/
def IsBandParametrisation {n : ℕ} (L : Skein.FramedLink I M) (b : Fin n → ℝ × ℝ → M) : Prop :=
  Skein.IsBandFamily I b ∧ (L : Set M) = Skein.bandSet b

variable [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

open Classical in
/-- The element of the skein module of the oriented manifold `M` given by a framed link `L` with
`n` components, the `i`-th of them **coloured** by the polynomial `P i`.  The link is given by
maps `b i` that parametrise its components, as in `Export.IsBandParametrisation L b`; maps that
parametrise no framed link get the value `0`.  When every colour is a monomial `z ^ k i` it is the
class of the link in which the `i`-th component is replaced by `k i` parallel copies along its
framing, and in general it is the extension of this that is linear in the colour of each
component.  With one colour on all components it is `Skein.thread`.  In `ℝ³` or `S³`, whose skein
module is the ring of scalars through the bracket, it is the multi-bracket of `L` at these colours.

See more: detcherry-kalfagianni-yang-tv-volume p.5
See more: le-roots-of-unity p.2
Convention: the first source forms the bracket in S³ over Laurent polynomials; here the skein element before that identification, as in the second, in any oriented smooth manifold, over any commutative ring with unit `A`; copies lie inside the given bands (`Skein.cable`); maps giving no framed link get 0. -/
def colouredLink (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ} (P : Fin n → R[X])
    (b : Fin n → ℝ × ℝ → M) : Skein.SkeinModule o R A :=
  if Skein.IsBandFamily I b then Skein.threadFamily o A P b else 0

end Export
