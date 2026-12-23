/-
The identity 1-cobordism of an oriented 0-manifold and the contraction 2-cobordism of a
1-cobordism out of the empty 0-manifold.
-/
import Canon.Lemmas.Khovanov.CornerCobordism

/-!
# The contraction cobordism of a basic cobordism

Let `b` be a 1-cobordism from the empty 0-manifold to an oriented 0-manifold `N`; for `N` the
0-manifold `n` and `b` without circles it is a basic `(n, 0)`-cobordism, an element of `Cob_n`.
The flip `W(b)` of `b`, upside down and with all orientations changed, is a 1-cobordism from `N`
to the empty 0-manifold, and the composite `b W(b)`, first `W(b)` and then `b`, is a 1-cobordism
from `N` to itself.  The identity 1-cobordism of `N` is the cylinder `N × [0, 1]`, written
`Vert`.  The contraction cobordism `S(b)` is a 2-cobordism from `b W(b)` to `Vert`: the surface
`b × [0, 1]`, which contracts each arc of `b` and its copy in `W(b)` to the two vertical arcs at
their ends.

## Main definitions

* `OneCobordism.compThroughEmpty c d`: the composite of a 1-cobordism `c` into the empty
  0-manifold followed by a 1-cobordism `d` out of it.
* `OneCobordism.contractionCobordism b`: the contraction cobordism `S(b)`, from the composite
  `b W(b)`, which is `b.flip.compThroughEmpty b`, to `OneCobordism.vert N`, the identity
  cobordism `Vert`.
-/

namespace OneCobordism

variable {E N N' : OrientedZeroManifold} [IsEmpty E.Pt]

/-- The arcs of a 1-cobordism `c` from `N` to the empty 0-manifold: each of them starts at a
plus point of `N` and ends at a minus point of `N`. -/
def cup (c : OneCobordism N E) : {x : N.Pt // N.isPlus x = true} ≃ {x // N.isPlus x = false} :=
  (Equiv.sumEmpty _ _).symm.trans (c.arc.trans (Equiv.sumEmpty _ _))

/-- The composite of a 1-cobordism `c` from `N` to the empty 0-manifold followed by a
1-cobordism `d` from the empty 0-manifold to `N'`: nothing is glued, so its arcs are the arcs of
`c`, with both ends in `N`, and the arcs of `d`, with both ends in `N'`, and its circles are
those of `c` and those of `d`. -/
def compThroughEmpty (c : OneCobordism N E) (d : OneCobordism E N') : OneCobordism N N' where
  arc := Equiv.sumCongr c.cup d.cap
  circles := c.circles + d.circles

/-- The component of the surface `b × [0, 1]` that carries a boundary circle of a 2-cobordism
from the composite of the flip of `b` and `b` to the vertical cobordism.  A circle of the
composite is a circle of the flip of `b` or a circle of `b`, and lies on the component of the
circle of `b` that it copies.  The vertical cobordism has no circles.  A boundary circle through
the ends of the arcs of the composite lies on the component of the arc of `b` through these
ends; the arcs of `b` are named by their minus ends. -/
def contractionComp (b : OneCobordism E N) :
    (b.flip.compThroughEmpty b).BoundaryCircle (vert N) →
      {y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles
  | .inl j => .inr ((finSumFinEquiv.symm j).elim id id)
  | .inr (.inl j) => j.elim0
  | .inr (.inr q) => .inl (Quotient.lift (Sum.elim b.cap.symm id)
      (fun s t h => (b.closing_capCup_vert_sameCycle_iff s t).1 h) q)

/-- The identity cobordism `Vert` and the **contraction cobordism** `S(b)` of a 1-cobordism `b`
from the empty 0-manifold to an oriented 0-manifold `N`, such as a basic `(n, 0)`-cobordism
`b ∈ Cob_n`, for which `N` is the 0-manifold `n`.

The target of `S(b)` is `Vert`, the identity 1-cobordism of `N`: the cylinder `N × [0, 1]`,
which is `OneCobordism.vert N`; its arcs join every point of `N` to itself and it has no
circles.  The source of `S(b)` is the composite `b W(b)`, a 1-cobordism from `N` to itself:
first the flip `W(b)` of `b`, from `N` to the empty 0-manifold, then `b`.  This composite is
`b.flip.compThroughEmpty b`: its arcs join the two ends of each arc of `b`, once for `W(b)` and
once for `b`, and it has the circles of `b` twice.

The 2-cobordism `S(b)` is the surface `b × [0, 1]`.  It has one component for every component
of `b`, and every component has genus `0`.  The component of an arc of `b` is a disc; its
boundary circle is formed by this arc, its copy in `W(b)` and the two vertical arcs of `Vert`
at the ends of the arc.  The component of a circle of `b` is an annulus between this circle and
its copy in `W(b)`.

See more: khovanov-functor-valued-tangles p.63
See more: khovanov-functor-valued-tangles p.63
Convention: a 2-cobordism is given as in `TwoCobordism`, by its components, their genera and the component of every boundary circle; the arcs of `b` are named by their minus ends; `b` may have circles, each giving an annulus, while the source takes `b` basic, in `Cob_n`. -/
def contractionCobordism (b : OneCobordism E N) :
    TwoCobordism (b.flip.compThroughEmpty b) (vert N) where
  Comp := {y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles
  genus _ := 0
  comp := b.contractionComp

end OneCobordism
