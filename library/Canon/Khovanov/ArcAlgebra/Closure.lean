/-
Closed one-manifolds obtained by closing up a resolved tangle diagram with crossingless matchings.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.Reach
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Tangle.KauffmanBracket
import Mathlib.Data.Fintype.Quotient

/-!
# Closures of resolved tangle diagrams by crossingless matchings

A flat `(m, n)`-tangle has `2 n` end points on its bottom line and `2 m` on its top line.  A
crossingless matching `a` of `2 n` points closes it from below and the mirror image of a
crossingless matching `c` of `2 m` points closes it from above.  The result is a family of circles
in the plane.  Flat tangles occur as the resolutions of tangle diagram codes `TangleB.PD`; the
vertical flat tangle is `KhovanovArc.vertical n`.

## Main definitions

* `KhovanovArc.Matching n`: the crossingless matchings of `2 n` points.
* `KhovanovArc.vertical n`: the code of the flat tangle of `2 n` vertical segments.
* `KhovanovArc.Circle D s a c`: the circles of the resolution `s` of `D` closed by `a` from below
  and by the mirror image of `c` from above.
* `KhovanovArc.Piece D f g`: the connected components of the surface between two closures.
-/

open TangleB

namespace KhovanovArc

/-- The set `Bⁿ` of crossingless matchings of `2 n` points on a line: pairings of `2 n` points on
the top edge of a strip with no points on its bottom edge by arcs that do not cross.

See more: khovanov-functor-valued-tangles p.12
Convention: a matching is a Temperley–Lieb diagram with no bottom points, the points numbered from the left starting with `0`; its mirror image `W(a)` is the reflected diagram. -/
def Matching (n : ℕ) : Type :=
  TemperleyLiebB.Diagram 0 (2 * n)
deriving DecidableEq, Fintype

namespace Matching

variable {n : ℕ}

/-- The other end of the arc of a matching at a point. -/
def partner (a : Matching n) (i : Fin (2 * n)) : Fin (2 * n) :=
  Sum.elim (fun j => j.elim0) id (a.1 (Sum.inr i))

/-- The pairing of a matching sends a point to its partner. -/
theorem apply_inr (a : Matching n) (i : Fin (2 * n)) : a.1 (Sum.inr i) = Sum.inr (a.partner i) := by
  unfold partner
  rcases a.1 (Sum.inr i) with j | j
  · exact j.elim0
  · rfl

/-- The partner of the partner of a point is the point. -/
theorem partner_partner (a : Matching n) (i : Fin (2 * n)) : a.partner (a.partner i) = i := by
  have h := a.2.1 (Sum.inr i)
  rw [a.apply_inr, a.apply_inr] at h
  exact Sum.inr_injective h

/-- A point is not its own partner. -/
theorem partner_ne (a : Matching n) (i : Fin (2 * n)) : a.partner i ≠ i := fun h =>
  a.2.2.1 (Sum.inr i) (by rw [a.apply_inr, h])

end Matching

/-- The code of the flat tangle `Vert` of `2 n` vertical segments, without crossings and circles.

See more: khovanov-functor-valued-tangles p.11
Convention: a flat tangle is a code `TangleB.PD` without crossings; here the `i`-th bottom point is joined to the `i`-th top point. -/
def vertical (n : ℕ) : PD (2 * n) (2 * n) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (TemperleyLiebB.idPartner (2 * n) p)
  edge_edge := by
    rintro (x | i | i)
    · exact x.1.elim0
    · rfl
    · rfl
  edge_ne := by
    rintro (x | i | i)
    · exact x.1.elim0
    · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
    · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h)
  oddOver := fun c => c.elim0
  loops := 0
  planar := PD.isPlanar_of_isDiagram (TemperleyLiebB.isDiagram_idPartner (2 * n))

variable {m n : ℕ}

/-- The pairing of the darts that closes up the resolution `s` of `D`: at a crossing the two arcs
of the resolution, at the bottom end points the arcs of `a`, at the top end points those of the
mirror image of `c`. -/
def closing (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) :
    D.Dart → D.Dart :=
  Sum.elim (fun x => Sum.inl (D.smooth s x))
    (Sum.elim (fun i => Sum.inr (Sum.inl (a.partner i)))
      fun j => Sum.inr (Sum.inr (c.partner j)))

/-- The points that are followed to find circles: the darts, and one point for each closed
component without crossings. -/
abbrev Point (D : PD (2 * n) (2 * m)) : Type :=
  D.Dart ⊕ Fin D.loops

/-- Two points are linked by an arc of the diagram or by the pairing `f` of the darts. -/
def Linked (D : PD (2 * n) (2 * m)) (f : D.Dart → D.Dart) : Point D → Point D → Prop
  | Sum.inl x, Sum.inl y => y = D.edge x ∨ y = f x
  | _, _ => False

instance (D : PD (2 * n) (2 * m)) (f : D.Dart → D.Dart) : DecidableRel (Linked D f) := fun p q =>
  match p, q with
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (y = D.edge x ∨ y = f x))
  | Sum.inl _, Sum.inr _ => isFalse id
  | Sum.inr _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- The points on one circle, for the closing pairing `f`. -/
def circleSetoid (D : PD (2 * n) (2 * m)) (f : D.Dart → D.Dart) : Setoid (Point D) :=
  Relation.EqvGen.setoid (Linked D f)

/-- The points in one connected component of the surface swept between the closing pairings `f`
and `g`. -/
def pieceSetoid (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) : Setoid (Point D) :=
  Relation.EqvGen.setoid fun p q => Linked D f p q ∨ Linked D g p q

instance (D : PD (2 * n) (2 * m)) (f : D.Dart → D.Dart) : DecidableRel (circleSetoid D f).r :=
  decidableRelEqvGen (Linked D f)

instance (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) : DecidableRel (pieceSetoid D f g).r :=
  decidableRelEqvGen fun p q => Linked D f p q ∨ Linked D g p q

/-- The circles of the closed one-manifold `W(c) D(s) a`, that is, the set of its connected
components: the flat tangle that is the resolution `s` of `D`, closed from below by the matching
`a` and from above by the mirror image of the matching `c`.  For `D = vertical n` these are the
circles of the composition `W(c) a` of two matchings, whose number is the exponent of the tensor
power in the arc algebra; in general there is a flat tangle between the two matchings.  A circle
is a class of points under following the arcs of `D`, the arcs of the resolution at the crossings
and the arcs of `a` and of `W(c)`; every closed component of `D` without crossings is a circle of
its own.

See more: khovanov-functor-valued-tangles p.14
Convention: a flat tangle may stand between the two matchings, the composition `W(c) a` being the case `D = vertical n`; it is given as a resolution `s` of a diagram code `D` (`false` the 0-resolution), so that all the resolutions of one diagram share their points; a flat tangle by itself is a code without crossings. -/
def Circle (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) : Type :=
  Quotient (circleSetoid D (closing D s a c))

instance (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) :
    DecidableEq (Circle D s a c) :=
  inferInstanceAs (DecidableEq (Quotient (circleSetoid D (closing D s a c))))

instance (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) :
    Fintype (Circle D s a c) :=
  inferInstanceAs (Fintype (Quotient (circleSetoid D (closing D s a c))))

/-- The connected components of the surface between the closures by the pairings `f` and `g`. -/
abbrev Piece (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) : Type :=
  Quotient (pieceSetoid D f g)

/-- The component of the surface that contains a circle of the first closure. -/
def pieceOfFirst (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) :
    Quotient (circleSetoid D f) → Piece D f g :=
  Quotient.map id fun x y h => Relation.EqvGen.mono (fun _ _ => Or.inl) x y h

/-- The component of the surface that contains a circle of the second closure. -/
def pieceOfSecond (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) :
    Quotient (circleSetoid D g) → Piece D f g :=
  Quotient.map id fun x y h => Relation.EqvGen.mono (fun _ _ => Or.inr) x y h

end KhovanovArc
