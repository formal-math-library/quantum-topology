/-
Smooth cobordisms between tangles in a box, and the movies that present them.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.KhovanovRozansky.Marking
import Canon.Knot.Movie
import Canon.Tangle.Presents

/-!
# Movies of tangle cobordisms

A tangle cobordism is an oriented smooth surface in a box times the interval `[0, 1]` of the times,
bounded by a tangle at the time `0`, a tangle at the time `1` and the common end points of the two
times the interval.  A movie shows it by finitely many frames: tangles in general position, each
with its marked diagram, such that between two consecutive frames one sees an isotopy of the plane,
a change of the marks on one strand, a Reidemeister move, the birth or the death of a circle, or a
saddle.  A step keeps the correspondence of the marks outside the disc in which it takes place.

Everything is smooth, as for links in `Canon.Knot.Movie`, whose cobordisms and movies are those
without end points; `KhovanovRozansky.TangleCobordism` is the notion for surfaces of class `C¹` in a
ball.  The surface is a product near its boundary and is prolonged beyond it: a tangle is prolonged
by vertical half-lines at its end points, and a cobordism by the products of these half-lines with
the times, of the first tangle with the times before `0` and of the second with those after `1`.
So every point of a prolonged surface is an inner point.

## Main definitions

* `FurtherTheorems.TangleMovie.TangleCobordism T₀ T₁`: oriented cobordisms between two tangles.
* `FurtherTheorems.TangleMovie.TangleCobordism.IsotopicB`: their isotopies relative to the boundary.
* `FurtherTheorems.TangleMovie.Frame`: the frames of movies, tangles with their marked diagrams.
* `FurtherTheorems.TangleMovie.TangleCobordism.Shows`: a cobordism shows a change of the picture.
* `FurtherTheorems.TangleMovie.Step`, `FurtherTheorems.TangleMovie.Movie`: steps and movies.
* `FurtherTheorems.TangleMovie.Movie.Presents`: a movie presents a cobordism.
-/

open Set KhovanovRozansky
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Cobordism

variable {k l k' l' : ℕ}

/-- The vertical unit vector that points into the box at a point of its bottom or top face. -/
noncomputable def inward (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 0, if p.2.2 = 0 then 1 else -1)

/-- Near its two ends every arc of the tangle runs with unit speed along a vertical line, and at
the parameters below `0` and above `1` it runs on along the half-lines outside the box. -/
def HasStraightEnds (T : TangleB k l) : Prop :=
  ∃ δ > 0, ∀ i s, (s < δ → T.arc i s = T.arc i 0 + s • inward (T.arc i 0)) ∧
    (1 - δ < s → T.arc i s = T.arc i 1 + (1 - s) • inward (T.arc i 1))

/-- The points of all curves of a tangle.  For a tangle with straight ends these are the points of
the tangle and of the vertical half-lines that prolong it outside the box. -/
def longCarrier (T : TangleB k l) : Set (ℝ × ℝ × ℝ) := ⋃ i, range (T.curve i)

/-- At the time `t` the prolonged surface `A`, oriented by the pair of fields of forms `c`, shows
the tangle `T` of the box of width `w` and height `h`: the level of `A` is the prolonged tangle, and
the pair (velocity of the tangle, direction of the time) is positive. -/
def IsLevel (w h : ℝ) (A : Set ((ℝ × ℝ × ℝ) × ℝ))
    (c : (ℝ × ℝ × ℝ) × ℝ → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ))
    (T : TangleB k l) (t : ℝ) : Prop :=
  T.width = w ∧ T.height = h ∧ HasStraightEnds T ∧ (∀ x, (x, t) ∈ A ↔ x ∈ longCarrier T) ∧
    ∀ i s, 0 < Knot.wedge (c (T.curve i s, t)) (deriv (T.curve i) s, 0) (0, 1)

/-- An oriented cobordism from the tangle `T₀` to the tangle `T₁`, two tangles in one box with the
same oriented end points `I`: a compact oriented smooth surface in the box times `[0, 1]` with the
boundary `T₀ × {0} ∪ T₁ × {1} ∪ I × [0, 1]`.

* `carrier` is the surface, prolonged: by the vertical half-lines at the end points times all
  times, by `T₀` times the times before `0` and by `T₁` times the times after `1`.
* `coframe` is a pair of fields of linear forms; their exterior product orients the surface, and
  only its sign on the surface counts.
* Every point lies in a smooth parametrized piece on which `coframe` is positive.
* Outside a compact part of the open box the surface does not depend on the time; near and before
  the time `0` its levels are `T₀`, near and after the time `1` they are `T₁`, both with their
  orientation.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: the ball is the box of `TangleB`, its great circle the rim of the strip `y = 0`; tangles run straight near their end points and surfaces are products near their boundary, prolonged beyond it; (direction of the tangle, time) is a positive pair at both ends: `∂S` is `T₀` minus `T₁`, outward normal first. -/
structure TangleCobordism (T₀ : TangleB k l) (T₁ : TangleB k' l') where
  /-- The prolonged surface. -/
  carrier : Set ((ℝ × ℝ × ℝ) × ℝ)
  /-- Two fields of linear forms whose exterior product orients the surface. -/
  coframe : (ℝ × ℝ × ℝ) × ℝ →
    (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)
  /-- The surface has all its limit points, so that its part in the box times `[0, 1]` is
  compact. -/
  isClosed' : IsClosed carrier
  /-- Every point lies in a parametrized piece of the surface on which `coframe` is positive. -/
  exists_chart' : ∀ p ∈ carrier, ∃ V φ, Knot.IsPositiveChart carrier coframe V φ ∧ p ∈ φ '' V
  /-- Outside a compact part of the open box the surface is constant in time. -/
  side' : ∃ K ⊆ TangleB.openBox T₀.width T₀.height, IsCompact K ∧
    ∀ x ∉ K, ∀ t, (x, t) ∈ carrier ↔ x ∈ longCarrier T₀
  /-- Near and before the time `0` the surface shows `T₀`. -/
  bottom' : ∃ δ > 0, ∀ t < δ, IsLevel T₀.width T₀.height carrier coframe T₀ t
  /-- Near and after the time `1` the surface shows `T₁`. -/
  top' : ∃ δ > 0, ∀ t > 1 - δ, IsLevel T₀.width T₀.height carrier coframe T₁ t

namespace TangleCobordism

variable {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S S' : TangleCobordism T₀ T₁)

/-- At the time `t` the cobordism shows the tangle `T`. -/
def HasLevel {k l : ℕ} (T : TangleB k l) (t : ℝ) : Prop :=
  IsLevel T₀.width T₀.height S.carrier S.coframe T t

/-- The surface of a cobordism, without its prolongations: its part in the box times `[0, 1]`. -/
def surface : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  S.carrier ∩ closure (TangleB.openBox T₀.width T₀.height) ×ˢ Icc 0 1

/-- The boundary of the surface of a cobordism: the two tangles, joined by the end points times
`[0, 1]`. -/
def boundary : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  S.surface \ TangleB.openBox T₀.width T₀.height ×ˢ Ioo 0 1

/-- The parity `υ₁(S)`: the number of circles of the boundary of `S` plus half the number of end
points of either tangle, which is its number of arcs.

See more: khovanov-rozansky-matrix-factorizations-i p.97
Convention: the two tangles, glued along their end points, are here the boundary of the surface `S`. -/
noncomputable def parityShift : ZMod 2 := Nat.card (ConnectedComponents S.boundary) + k

/-- The degree `υ₂(S)`: `n - 1` times the Euler characteristic of the surface minus half the number
of end points of either tangle, which is its number of arcs.

See more: khovanov-rozansky-matrix-factorizations-i p.97 -/
noncomputable def degreeShift (n : ℕ) : ℤ :=
  (n - 1) * (AlgebraicTopology.eulerCharacteristic S.surface - k)

/-- Two cobordisms are isotopic relative to the boundary: there are diffeomorphisms `ψ u` of
`ℝ³ × ℝ`, smooth also in the real number `u`, with `ψ 0` the identity, which fix every point
outside the open box times `(0, 1)`, such that `ψ 1` maps the first surface onto the second and
positive parametrized pieces to positive ones.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: the isotopy is an ambient one, and its parameter runs over the whole real line. -/
def IsotopicB : Prop :=
  ∃ ψ : ℝ → ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ), 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ)⟯
      ((ℝ × ℝ × ℝ) × ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ × ℝ) × ℝ) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ u, ∀ p ∉ TangleB.openBox T₀.width T₀.height ×ˢ Ioo 0 1, ψ u p = p) ∧
      ψ 1 '' S.carrier = S'.carrier ∧
      ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
        Knot.IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)

end TangleCobordism

end Cobordism

section Pictures

variable {k l m : ℕ}

/-- The closed round disc with centre `c` and radius `r`. -/
def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2}

/-- The open round disc with centre `c` and radius `r`. -/
def openDisc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < r ^ 2}

/-- An arc on the curves of a tangle with `k` arcs and `l` circles: a component and its first and
its last parameter. -/
abbrev SubArc (k l : ℕ) : Type := (Fin k ⊕ Fin l) × ℝ × ℝ

/-- All that the closed disc with centre `c` and radius `r` contains of the diagram of `T` are the
arcs `A j`, with only their end points on the circle. -/
def MeetsDisc (T : TangleB k l) (c : ℝ × ℝ) (r : ℝ) (A : Fin m → SubArc k l) : Prop :=
  ∀ i s, (TangleB.proj (T.curve i s) ∈ disc c r ↔
      ∃ j, i = (A j).1 ∧ ∃ u ∈ Icc (A j).2.1 (A j).2.2, TangleB.SameParam i s u) ∧
    (TangleB.proj (T.curve i s) ∈ openDisc c r ↔
      ∃ j, i = (A j).1 ∧ ∃ u ∈ Ioo (A j).2.1 (A j).2.2, TangleB.SameParam i s u)

/-- The pairs of parameters at which the arcs `A i` and `A j` have a common point in the diagram of
`T`; for the double points of one arc, the smaller parameter comes first. -/
def doublePoints (T : TangleB k l) (A : Fin m → SubArc k l) (i j : Fin m) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (A i).2.1 (A i).2.2 ∧ p.2 ∈ Icc (A j).2.1 (A j).2.2 ∧ (i = j → p.1 < p.2) ∧
    TangleB.proj (T.curve (A i).1 p.1) = TangleB.proj (T.curve (A j).1 p.2)}

/-- At the double point `p` the arc `A i` passes in front of the arc `A j`. -/
def IsOver (T : TangleB k l) (A : Fin m → SubArc k l) (i j : Fin m) (p : ℝ × ℝ) : Prop :=
  TangleB.InFront (T.curve (A i).1 p.1) (T.curve (A j).1 p.2)

/-- In the disc `T` has one arc without double points and `T'` has the same arc with one: a kink is
added. -/
def AddsKink (T T' : TangleB k l) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ A : Fin 1 → SubArc k l, MeetsDisc T c r A ∧ MeetsDisc T' c r A ∧
    doublePoints T A 0 0 = ∅ ∧ ∃ p, doublePoints T' A 0 0 = {p}

/-- In the disc `T` has two disjoint arcs without double points and `T'` has the same arcs, the
first of which passes in front of the second at two points: one strand is pushed over another. -/
def AddsBigon (T T' : TangleB k l) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ A : Fin 2 → SubArc k l, MeetsDisc T c r A ∧ MeetsDisc T' c r A ∧
    (∀ i j, doublePoints T A i j = ∅) ∧ (∀ i, doublePoints T' A i i = ∅) ∧
    ∃ p q, doublePoints T' A 0 1 = {p, q} ∧ p.1 < q.1 ∧ IsOver T' A 0 1 p ∧ IsOver T' A 0 1 q

/-- In the disc `T` and `T'` have the same three arcs without self-crossings, of which each passes
in front of the later ones at one point, and on every arc the two crossings come in one order in
`T` and in the other order in `T'`: a strand is moved across a crossing.  The number `u i j` is the
parameter on the arc `A i` of its crossing with `A j`. -/
def SlidesTriangle (T T' : TangleB k l) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ A : Fin 3 → SubArc k l, MeetsDisc T c r A ∧ MeetsDisc T' c r A ∧
    (∀ i, doublePoints T A i i = ∅ ∧ doublePoints T' A i i = ∅) ∧
    ∃ u u' : Fin 3 → Fin 3 → ℝ,
      (∀ i j, i < j → doublePoints T A i j = {(u i j, u j i)} ∧ IsOver T A i j (u i j, u j i) ∧
        doublePoints T' A i j = {(u' i j, u' j i)} ∧ IsOver T' A i j (u' i j, u' j i)) ∧
      ∀ i j m, i ≠ j → i ≠ m → j ≠ m → (u i j < u i m ↔ u' i m < u' i j)

end Pictures

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- A marked oriented tangle diagram, given by its code, whose strands start at the end points where
`ε` is true and end at the others.

See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: the end points lie on a bottom and a top line, from left to right. -/
structure MarkedCode (ε : Fin a ⊕ Fin b → Bool) where
  /-- The code of the diagram. -/
  code : TangleB.PD a b
  /-- The orientation. -/
  orientation : code.Orientation
  /-- The marks. -/
  marking : Marking code
  /-- The strands start at the end points where `ε` is true. -/
  out_eq : ∀ p : Fin a ⊕ Fin b, orientation.out
    (Sum.inr p : (Fin code.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = ε p

/-- The marks of a marked diagram, its end points included. -/
abbrev MarkedCode.Mark (M : MarkedCode ε) : Type := M.marking.Mark M.orientation

/-- The arcs of a marked diagram between consecutive marks, each the pair of its first and its last
mark. -/
abbrev MarkedCode.arcs (M : MarkedCode ε) : List (M.Mark × M.Mark) := M.marking.arcs M.orientation

/-- The tangle `T`, with straight ends, is in general position, `M` is its diagram with marks, and
`place` puts every mark at the point of the tangle where it belongs: the end points of the code at
the end points of the tangle; the marks on a segment that leaves a crossing or starts at an end
point, in their order, behind its start and before the next crossing or end point; the marks on a
closed component without crossings, in their order, on one turn.  Each such component has a mark. -/
def IsPlaced {k l : ℕ} (T : TangleB k l) (M : MarkedCode ε) (place : M.Mark → ℝ × ℝ × ℝ) : Prop :=
  HasStraightEnds T ∧ T.HasGenericProjection ∧ (∀ j, 0 < M.marking.loopMarks j) ∧
  ∃ (comp : M.code.Dart → Fin k ⊕ Fin l) (par : M.code.Dart → ℝ)
    (loop : Fin M.code.loops ≃ {j : Fin l // ∀ s, TangleB.proj (T.circle j s) ∉ T.crossings}),
    M.code.IsMarking M.orientation T comp par ∧
    (∀ p, place (M.marking.boundaryMark _ p) = T.curve (comp (Sum.inr p)) (par (Sum.inr p))) ∧
    (∀ e, ∃ θ : Fin (M.marking.marks e.1) → ℝ, StrictMono θ ∧ ∀ r, 0 < θ r ∧
      place (M.marking.arcMark _ e r) = T.curve (comp e.1) (par e.1 + θ r) ∧
      T.curve (comp e.1) (par e.1 + θ r) ∈ TangleB.openBox T.width T.height ∧
      ∀ s ∈ Ioc 0 (θ r), TangleB.proj (T.curve (comp e.1) (par e.1 + s)) ∉ T.crossings) ∧
    ∀ j, ∃ θ : Fin (M.marking.loopMarks j) → ℝ, StrictMono θ ∧ (∀ r r', θ r < θ r' + 1) ∧
      ∀ r, place (M.marking.loopMark _ j r) = T.circle (loop j) (θ r)

/-- The closed plane curve below `γ`, without double points, runs counterclockwise: at a lowest point
it runs to the right. -/
def IsCounterclockwise (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ s, (∀ t, (γ s).2.2 ≤ (γ t).2.2) ∧ 0 < (deriv γ s).1

/-- A frame of a movie: a tangle in general position with its marked diagram, which has the direction
of the tangle.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: a frame keeps the tangle over its diagram and the points of the marks; closed components without crossings carry marks, which p.97 adds, and have the direction `true` when they run counterclockwise. -/
structure Frame (ε : Fin a ⊕ Fin b → Bool) where
  /-- The number of arcs of the tangle. -/
  numArcs : ℕ
  /-- The number of closed components of the tangle. -/
  numCircles : ℕ
  /-- The tangle. -/
  tangle : TangleB numArcs numCircles
  /-- Its marked diagram. -/
  diagram : MarkedCode ε
  /-- The points of the tangle that carry the marks. -/
  place : diagram.Mark → ℝ × ℝ × ℝ
  /-- The diagram is the diagram of the tangle. -/
  isPlaced : IsPlaced tangle diagram place
  /-- The closed components without crossings have the direction of the tangle. -/
  loopDir_iff : ∀ j r i, place (diagram.marking.loopMark _ j r) ∈ range (tangle.circle i) →
    (diagram.orientation.loopDir j = true ↔ IsCounterclockwise (tangle.circle i))

section Steps

variable (A : Set ((ℝ × ℝ × ℝ) × ℝ)) (F G : Frame ε) (r t : ℝ)
  (R : F.diagram.Mark → G.diagram.Mark → Prop)

/-- The open rectangle onto which the open box of a frame projects. -/
def Frame.rectangle : Set (ℝ × ℝ) := Ioo 0 F.tangle.width ×ˢ Ioo 0 F.tangle.height

/-- The tangle `T` is the tangle of the frame `G`, up to the numbering of the components. -/
def Frame.IsTangle {k l : ℕ} (G : Frame ε) (T : TangleB k l) : Prop :=
  ∃ e : Fin k ⊕ Fin l ≃ Fin G.numArcs ⊕ Fin G.numCircles, ∀ i, T.curve i = G.tangle.curve (e i)

/-- From the time `r` to the time `t` the levels of `A` are the tangles of the smooth family `Φ`,
all with straight ends, which begins with the tangle of `F` and ends with that of `G`. -/
def IsTrace (Φ : ℝ → TangleB F.numArcs F.numCircles) : Prop :=
  TangleB.IsSmoothFamily Φ ∧ Φ r = F.tangle ∧ G.IsTangle (Φ t) ∧
    ∀ τ ∈ Icc r t, HasStraightEnds (Φ τ) ∧ ∀ x, (x, τ) ∈ A ↔ x ∈ longCarrier (Φ τ)

/-- The region `U` lies in the rectangle of `F`, and from the time `r` to the time `t` the levels of
`A` are the tangle of `F`, except over `U`. -/
def IsStillOff (U : Set (ℝ × ℝ)) : Prop :=
  U ⊆ F.rectangle ∧
    ∀ τ ∈ Icc r t, ∀ x, TangleB.proj x ∉ U → ((x, τ) ∈ A ↔ x ∈ longCarrier F.tangle)

/-- Off the interior `V` of the region `U` the frames have the same marks, which `R` relates, and
the diagram crosses the boundary of `U` in marks. -/
def AgreeOff (U V : Set (ℝ × ℝ)) : Prop :=
  (∀ x y, R x y ↔ F.place x = G.place y ∧ TangleB.proj (F.place x) ∉ V) ∧
    (∀ x, TangleB.proj (F.place x) ∉ V → ∃ y, R x y) ∧
    (∀ y, TangleB.proj (G.place y) ∉ V → ∃ x, R x y) ∧
    ∀ p ∈ F.tangle.carrier, TangleB.proj p ∈ U \ V → ∃ x, F.place x = p

/-- Over `V` there is no end of an arc that runs from one mark to the next without a crossing.  So a
mark over `V` stands alone between two crossings, where a marked diagram needs one. -/
def Frame.HasFewMarks (V : Set (ℝ × ℝ)) : Prop :=
  ∀ e ∈ F.diagram.arcs, TangleB.proj (F.place e.1) ∉ V ∧ TangleB.proj (F.place e.2) ∉ V

/-- From `F` to `G` the diagram, with its marks, is moved by an isotopy `h` of the plane. -/
def IsPlaneIsotopy : Prop :=
  ∃ (Φ : ℝ → TangleB F.numArcs F.numCircles)
    (h : ℝ → (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)),
    IsTrace A F G r t Φ ∧ ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => h p.1 p.2) ∧ (∀ p, h r p = p) ∧
    (∀ τ, ∀ p ∉ F.rectangle, h τ p = p) ∧
    (∀ τ ∈ Icc r t, ∀ i s,
      TangleB.proj ((Φ τ).curve i s) = h τ (TangleB.proj (F.tangle.curve i s))) ∧
    (∀ x y, R x y ↔ TangleB.proj (G.place y) = h t (TangleB.proj (F.place x))) ∧
    (∀ x, ∃ y, R x y) ∧ ∀ y, ∃ x, R x y

/-- From `F` to `G` the tangle rests and one mark `y` is erased, next to a mark `x` with no crossing
between them.  Every other mark is related to the mark at its place, and `y` to the same as `x`. -/
def IsErasure : Prop :=
  IsStillOff A F r t ∅ ∧ G.IsTangle F.tangle ∧
    ∃ x y, x ≠ y ∧ ((x, y) ∈ F.diagram.arcs ∨ (y, x) ∈ F.diagram.arcs) ∧
    (∀ z', R y z' ↔ R x z') ∧ (∀ z ≠ y, ∀ z', R z z' ↔ F.place z = G.place z') ∧
    (∀ z ≠ y, ∃ z', F.place z = G.place z') ∧ ∀ z', ∃ z ≠ y, F.place z = G.place z'

/-- From `F` to `G` one sees one Reidemeister move in a round disc.  It occurs at the time `t₀`, the
only time at which the tangle is not in general position. -/
def IsReidemeisterStep : Prop :=
  ∃ (Φ : ℝ → TangleB F.numArcs F.numCircles) (c : ℝ × ℝ) (ρ t₀ : ℝ),
    IsTrace A F G r t Φ ∧ t₀ ∈ Ioo r t ∧ disc c ρ ⊆ F.rectangle ∧
    (∀ τ ∈ Icc r t, (Φ τ).HasGenericProjection ↔ τ ≠ t₀) ∧
    (∀ τ ∈ Icc r t, ∀ i s,
      (TangleB.proj (F.tangle.curve i s) ∉ disc c ρ → (Φ τ).curve i s = F.tangle.curve i s) ∧
      (TangleB.proj (F.tangle.curve i s) ∈ disc c ρ →
        TangleB.proj ((Φ τ).curve i s) ∈ disc c ρ)) ∧
    (AddsKink F.tangle (Φ t) c ρ ∨ AddsKink (Φ t) F.tangle c ρ ∨ AddsBigon F.tangle (Φ t) c ρ ∨
      AddsBigon (Φ t) F.tangle c ρ ∨ SlidesTriangle F.tangle (Φ t) c ρ) ∧
    AgreeOff F G R (disc c ρ) (openDisc c ρ) ∧ F.HasFewMarks (openDisc c ρ) ∧
    G.HasFewMarks (openDisc c ρ)

/-- The frame `G` has one round circle with one mark more than `F`.  The circle lies at the constant
depth `y`, its squared radius at the time `τ` is `q τ`, and it shrinks to a point at the time `t₀`:
it is there after `t₀` if `lt` is `<`, and before `t₀` if `lt` is `>`. -/
def IsCircleStep (lt : ℝ → ℝ → Prop) : Prop :=
  ∃ (c : ℝ × ℝ) (ρ y t₀ : ℝ) (q : ℝ → ℝ), t₀ ∈ Ioo r t ∧ 0 < ρ ∧ IsStillOff A F r t (disc c ρ) ∧
    (∀ τ ∈ Icc r t, ∀ x, TangleB.proj x ∈ disc c ρ →
      ((x, τ) ∈ A ↔ x.2.1 = y ∧ (x.1 - c.1) ^ 2 + (x.2.2 - c.2) ^ 2 = q τ)) ∧
    (∀ τ ∈ Icc r t, (lt τ t₀ → q τ < 0) ∧ (lt t₀ τ → 0 < q τ ∧ q τ < ρ ^ 2)) ∧
    AgreeOff F G R (disc c ρ) (openDisc c ρ) ∧ ∃! y, TangleB.proj (G.place y) ∈ openDisc c ρ

/-- From `F` to `G` one sees a saddle in the image of the square `[-1, 1]²` under an affine
bijection `e` of the plane.  It lies at the constant depth `y`, and at the time `τ` it is the curve
`p² = γ q τ` in the coordinates `(p, q)` of the square.  At the time `t₀` two arcs that run through
the square from its lower to its upper side turn into two that do not, or conversely. -/
def IsSaddleStep : Prop :=
  ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (y t₀ : ℝ) (γ : ℝ → ℝ → ℝ),
    let U := e '' Icc (-1, -1) (1, 1)
    let V := e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)
    t₀ ∈ Ioo r t ∧ IsStillOff A F r t U ∧
    (∀ τ ∈ Icc r t, ∀ p ∈ Icc ((-1, -1) : ℝ × ℝ) (1, 1), ∀ x, TangleB.proj x = e p →
      ((x, τ) ∈ A ↔ x.2.1 = y ∧ p.1 ^ 2 = γ p.2 τ)) ∧
    (∀ τ ∈ Icc r t, ∀ q ∈ Icc (-1 : ℝ) 1, γ q τ < 1) ∧
    ((∀ τ ∈ Icc r t, (τ < t₀ → Knot.IsThroughProfile fun q => γ q τ) ∧
        (t₀ < τ → Knot.IsCutProfile fun q => γ q τ)) ∨
      ∀ τ ∈ Icc r t, (τ < t₀ → Knot.IsCutProfile fun q => γ q τ) ∧
        (t₀ < τ → Knot.IsThroughProfile fun q => γ q τ)) ∧
    AgreeOff F G R U V ∧ F.HasFewMarks V ∧ G.HasFewMarks V

end Steps

section Presentation

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁)

/-- From the time `r` to the time `t` the cobordism `S` shows a change of the kind `κ` from the frame
`F` to the frame `G`, where `R` relates each mark of `F` to the same mark of `G`.  Near the time `r`
it shows the first frame and near the time `t` the second one.  In between one sees one Reidemeister
move, the birth or the death of a circle, or a saddle, each in a small part of the diagram outside of
which nothing moves; or an isotopy of the plane; or, if there is no kind, no change but that a mark
is erased or added.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: the last two kinds leave the diagram as it is and are not counted in the source; births, deaths and saddles are flat; where a move takes place its disc cuts the diagram in marks. -/
def TangleCobordism.Shows (F G : Frame ε) (κ : Option Knot.MoveKind)
    (R : F.diagram.Mark → G.diagram.Mark → Prop) (r t : ℝ) : Prop :=
  r < t ∧ (∀ᶠ τ in 𝓝 r, S.HasLevel F.tangle τ) ∧ (∀ᶠ τ in 𝓝 t, S.HasLevel G.tangle τ) ∧
    match κ with
    | none => IsErasure S.carrier F G r t R ∨ IsErasure S.carrier G F r t (flip R)
    | some .isotopy => IsPlaneIsotopy S.carrier F G r t R
    | some .reidemeister => IsReidemeisterStep S.carrier F G r t R
    | some .birth => IsCircleStep S.carrier F G r t R (· < ·)
    | some .death => IsCircleStep S.carrier G F r t (flip R) (· > ·)
    | some .saddle => IsSaddleStep S.carrier F G r t R

/-- A **step** of a movie, from one frame to the next: their diagrams differ by one move, which some
cobordism shows.  The relation between the marks says which strands of the two frames correspond.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: the moves are those of `TangleCobordism.Shows`, with isotopies of the plane and changes of marks, under which a diagram stays the same in the source. -/
structure Step (F G : Frame ε) where
  /-- The kind of the change of the picture, `none` when only a mark is erased or added. -/
  kind : Option Knot.MoveKind
  /-- A mark before the change is the same as a mark after it. -/
  marks : F.diagram.Mark → G.diagram.Mark → Prop
  /-- Some cobordism shows the change. -/
  exists_shows : ∃ (F₀ F₁ : Frame ε) (S : TangleCobordism F₀.tangle F₁.tangle) (r t : ℝ),
    S.Shows F G kind marks r t

/-- The quiver of movies: its vertices are the frames and its arrows are the steps. -/
abbrev movieQuiver (ε : Fin a ⊕ Fin b → Bool) : Quiver (Frame ε) := ⟨Step⟩

/-- A **movie** from the frame `F` to the frame `G`: a finite chain of frames, any two neighbours of
which differ by a step, that is by a Reidemeister move, a birth, a death or a saddle, or by no more
than an isotopy of the plane or a mark.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: isotopies of the plane and changes of marks, under which a diagram stays the same, are steps of their own. -/
abbrev Movie (F G : Frame ε) : Type := @Quiver.Path _ (movieQuiver ε) F G

/-- Up to the time `t` the cobordism `S` shows the movie: up to some time it rests on the first
frame, and then it shows the steps of the movie one after the other, the last one up to the time
`t`. -/
def Movie.IsShownBy {F : Frame ε} : ∀ {G : Frame ε}, Movie F G → ℝ → Prop
  | _, @Quiver.Path.nil _ (movieQuiver _) _, t => ∀ τ ≤ t, S.HasLevel F.tangle τ
  | _, @Quiver.Path.cons _ (movieQuiver _) _ _ _ m s, t =>
    ∃ r, Movie.IsShownBy m r ∧ S.Shows _ _ s.kind s.marks r t

end Presentation

/-- The movie `z` presents the tangle cobordism `S` between the tangles of its first and its last
frame: some cobordism isotopic to `S` relative to the boundary shows the frames of `z` at
increasing times, and between any two consecutive frames the step of `z`.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: isotopies of the plane and changes of marks, under which a diagram stays the same, are steps of their own. -/
def Movie.Presents {F G : Frame ε} (z : Movie F G) (S : TangleCobordism F.tangle G.tangle) : Prop :=
  ∃ S', S.IsotopicB S' ∧ Movie.IsShownBy S' z 1

end FurtherTheorems.TangleMovie
