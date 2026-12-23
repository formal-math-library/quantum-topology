/-
Movies of link cobordisms: frames, elementary steps, and the movies that present a cobordism.
-/
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder
import Canon.Diagram.Presents
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.FurtherTheory.CobordismIsotopy
import Mathlib.Combinatorics.Quiver.Path

/-!
# Movies of link cobordisms

The last coordinate of `ℝ³ × [0, 1]` is the time, and `ℝ³` is projected to the plane along the
vertical direction.  A link cobordism is then seen as a movie: at all but finitely many times its
level is a link whose projection is a link diagram, and between two diagrams taken close enough
to one another one sees a plane isotopy, one Reidemeister move, the birth of a circle, the death
of a circle, or a saddle.

Here a movie is a finite chain of oriented codes `Diagram.PD`, with a step between any two
consecutive codes.  A step records the kind of the change, which darts and which free loops of
the first code are still there in the second one, and which free loops have been joined to, or
split off, which strands.  The movie is shown by a sequence of frames, one for each of its
codes: links in general position with the codes placed on their diagrams.  With these frames it
presents a link cobordism `S` when an isotopy relative to the boundary moves `S` to a cobordism
`S'` whose movie this is, as one moves a surface into generic position: `S'` is cut exactly at the
links of the frames into pieces, each of which is the elementary cobordism of the step there,
apart from planar isotopies.
A movie of a single frame presents the product cobordism of the link of that frame.

## Main definitions

* `Knot.Frame X`: a link in general position with the oriented code `X` placed on its diagram.
* `Knot.MoveKind`: the five kinds of change between consecutive frames.
* `Knot.MovieStep X Y`, `Knot.Movie X Y`: the steps and the movies between oriented codes.
* `Knot.MovieStep.IsRealizedBy`: a link cobordism between two frames is the elementary cobordism
  of a step.
* `Knot.IsPlanarIsotopy`, `Knot.MovieStep.IsShownBy`: a planar isotopy between two frames of one
  code, and a link cobordism that is the elementary cobordism of a step apart from planar
  isotopies.
* `Knot.Movie.IsCutExactly`: a link cobordism is cut exactly at the frames of a movie into the
  pieces of its steps.
* `Knot.Movie.Represents`: a movie with its frames presents a link cobordism.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The vertical cylinder of `ℝ³` over a set `U` of the plane: the points whose vertical
projection lies in `U`. -/
def vertCylinder (U : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Diagram.vertProj ⁻¹' U

/-- The closed square of the plane with centre `0` and side `2`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 1}

/-- A frame of a movie, showing the oriented code `X`: a link of `ℝ³` whose vertical projection
is a plane diagram, that is a link diagram, together with a placement of the code on that
diagram.  The functions `comp` and `par` put the darts of the code at the crossings of the
diagram, as in `Diagram.PD.IsMarking`, so that the code is the code of the diagram; and `loop`
numbers the components of the diagram that pass through no crossing by the free loops of the
code.

See more: bar-natan-tangles-cobordisms p.30 ; bar-natan-tangles-cobordisms p.29
Convention: a frame keeps the link above its diagram and the code's placement on it, to compare frames. The link is directed by its parametrization. A code records no place for a free loop, so the bit of a loop names neither of its two directions in the plane and is not compared, as in `Diagram.PD.Presents`. -/
structure Frame (X : Σ P : Diagram.PD, P.Orientation) where
  /-- The number of components of the link. -/
  n : ℕ
  /-- The link shown by the frame. -/
  link : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n
  /-- The plane diagram of the link. -/
  diagram : Diagram.PlaneDiagram n
  /-- The diagram is the vertical projection of the link. -/
  isProjectionOf : diagram.IsProjectionOf link
  /-- The component on which a dart of the code is placed. -/
  comp : X.1.Dart → Fin n
  /-- The parameter at which a dart of the code is placed. -/
  par : X.1.Dart → ℝ
  /-- The darts are placed at the crossings of the diagram, and the code is read off it. -/
  isMarking : X.1.IsMarking X.2 diagram comp par
  /-- The component without crossings that a free loop of the code stands for. -/
  loop : Fin X.1.loops ≃ {i : Fin n // ∀ θ, diagram i θ ∉ diagram.crossings}

namespace Frame

variable {X : Σ P : Diagram.PD, P.Orientation}

/-- The point of the plane at which a frame puts the dart `d`: the crossing of `d`. -/
def dartPoint (F : Frame X) (d : X.1.Dart) : EuclideanSpace ℝ (Fin 2) :=
  F.diagram (F.comp d) (F.par d)

/-- The direction in which the dart `d` leaves its crossing in a frame: the velocity of its
branch if the curve runs out of the crossing along `d`, and the opposite vector if not. -/
noncomputable def dartDir (F : Frame X) (d : X.1.Dart) : EuclideanSpace ℝ (Fin 2) :=
  if X.2.out d = true then deriv (F.diagram (F.comp d)) (F.par d)
  else -deriv (F.diagram (F.comp d)) (F.par d)

/-- The strand of the diagram of a frame along the dart `d`: the arc of the curve that begins at
the crossing of `d`, leaves it along `d` and ends at the first crossing that it meets, both ends
included. -/
def strand (F : Frame X) (d : X.1.Dart) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ θ ≥ (0 : ℝ),
    x = F.diagram (F.comp d) (F.par d + if X.2.out d = true then θ else -θ) ∧
    ∀ θ' ∈ Set.Ioo 0 θ,
      F.diagram (F.comp d) (F.par d + if X.2.out d = true then θ' else -θ') ∉
        F.diagram.crossings}

end Frame

/-- The kinds of change between two consecutive frames of a movie: an isotopy of the plane, a
Reidemeister move, the birth of a circle, the death of a circle, a saddle.

See more: bar-natan-tangles-cobordisms p.30
Convention: the isotopy of the plane, in which no crossing appears or disappears, is counted as a kind of its own; the three Reidemeister moves, in both directions, form one kind; a cup is called a birth and a cap a death. -/
inductive MoveKind
  | isotopy
  | reidemeister
  | birth
  | death
  | saddle
  deriving DecidableEq

/-- A step of a movie from the oriented code `X` to the oriented code `Y`: the kind of the
change, and four relations between the darts and the free loops of `X` and those of `Y`.  A dart
of `X` is related to the dart of `Y` that it becomes, and likewise for the free loops; a free
loop of `X` is related to the darts of `Y` along whose strands it has come to lie, and a dart of
`X` to the free loops of `Y` that have come off its strand.  What the change creates or destroys
is related to nothing. -/
def MovieStep (X Y : Σ P : Diagram.PD, P.Orientation) : Type :=
  MoveKind × (X.1.Dart → Y.1.Dart → Prop) × (Fin X.1.loops → Fin Y.1.loops → Prop) ×
    (Fin X.1.loops → Y.1.Dart → Prop) × (X.1.Dart → Fin Y.1.loops → Prop)

namespace MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The kind of the change made by a step. -/
def kind (s : MovieStep X Y) : MoveKind := s.1

/-- The relation of a step between the darts: a dart before the change and the dart that it is
after the change. -/
def dart (s : MovieStep X Y) : X.1.Dart → Y.1.Dart → Prop := s.2.1

/-- The relation of a step between the free loops: a free loop before the change and the free
loop that it is after the change. -/
def loop (s : MovieStep X Y) : Fin X.1.loops → Fin Y.1.loops → Prop := s.2.2.1

/-- The relation of a step between the free loops before the change and the darts after it: a
free loop and a dart along whose strand the loop lies after the change, the loop having been
joined to that strand or having got crossings. -/
def loopDart (s : MovieStep X Y) : Fin X.1.loops → Y.1.Dart → Prop := s.2.2.2.1

/-- The relation of a step between the darts before the change and the free loops after it: a
dart and a free loop that lies along the strand of the dart before the change, the loop having
been split off that strand or having lost its crossings. -/
def dartLoop (s : MovieStep X Y) : X.1.Dart → Fin Y.1.loops → Prop := s.2.2.2.2

end MovieStep

/-- The quiver of movies: its vertices are the oriented codes and its arrows are the steps. -/
abbrev movieQuiver : Quiver (Σ P : Diagram.PD, P.Orientation) := ⟨MovieStep⟩

/-- A movie from the oriented code `X` to the oriented code `Y`: a finite chain of oriented
codes, the frames, which begins with `X` and ends with `Y`, with a step between any two
consecutive frames; that is, a path from `X` to `Y` in the quiver of movies. -/
abbrev Movie (X Y : Σ P : Diagram.PD, P.Orientation) : Type := @Quiver.Path _ movieQuiver X Y

/-- The movie with the single frame `X` and no step. -/
abbrev Movie.nil (X : Σ P : Diagram.PD, P.Orientation) : Movie X X :=
  @Quiver.Path.nil _ movieQuiver X

/-- The movie `m` from `X` to `Y` followed by a step from `Y` to `Z`. -/
abbrev Movie.snoc {X Y Z : Σ P : Diagram.PD, P.Orientation} (m : Movie X Y)
    (s : MovieStep Y Z) : Movie X Z :=
  @Quiver.Path.cons _ movieQuiver _ _ _ m s

section Steps

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The cobordism `E` between the links of the frames `F` and `G` is the trace of the smooth
family `Φ` of links, which ends at the link of `G` with its components renumbered by the
bijection `e`: `Φ 0` is the link of `F`, the component of `Φ 1` with the number `i` is the
component of the link of `G` with the number `e i`, and at every time `t` from `0` to `1` the
level of `E` is the image of `Φ t`.  So the components of the two links need not be numbered
alike. -/
def IsTrace (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧ Φ 0 = F.link ∧
    (∀ i θ, Φ 1 i θ = G.link (e i) θ) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier

/-- The family `Φ` of links, which ends at the link of the frame `G` with its components
renumbered by the bijection `e`, carries the dart `d` of the frame `F` to the dart `d'` of `G`:
the crossing of `d` moves to the crossing of `d'`.  There are parameters `u t` on the component
of `d` and `v t` on the component of the next dart at its crossing, continuous in the time `t`,
which at every time are two different points of the link `Φ t` with the same projection; they
begin at the parameters of `d` and of the next dart, and end at the parameters of `d'` and of
the dart next to `d'`, up to whole turns: as angles.  Moreover `d'` lies on the component that
the component of `d` has become, the one with the number `e i` if `d` lies on the component with
the number `i`, likewise for the next darts, and `d'` leaves its crossing, or arrives at it, as
`d` does. -/
def CarriesDart (F : Frame X) (G : Frame Y)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (d : X.1.Dart) (d' : Y.1.Dart) : Prop :=
  G.comp d' = e (F.comp d) ∧ G.comp (Y.1.rot d') = e (F.comp (X.1.rot d)) ∧
    Y.2.out d' = X.2.out d ∧
    ∃ u v : ℝ → ℝ, ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
      u 0 = F.par d ∧ v 0 = F.par (X.1.rot d) ∧
      ((u 1 : ℝ) : Real.Angle) = (G.par d' : ℝ) ∧
      ((v 1 : ℝ) : Real.Angle) = (G.par (Y.1.rot d') : ℝ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Diagram.vertProj (Φ t (F.comp d) (u t)) =
            Diagram.vertProj (Φ t (F.comp (X.1.rot d)) (v t)) ∧
          ¬ Diagram.SameParam (F.comp d) (F.comp (X.1.rot d)) (u t) (v t)

/-- The step `s` follows the family `Φ` of links from the frame `F` to the frame `G`, where the
family ends at the link of `G` with its components renumbered by the bijection `e`, so that the
component of `F` with the number `i` becomes the component of `G` with the number `e i`.  The
darts in relation are those that the family carries to one another, the free loops in relation
are those that stand for a component and for the component that it becomes, and a free loop and
a dart are in relation when the loop stands for the component on which the dart is placed,
before or after the family. -/
def TracksFamily (F : Frame X) (G : Frame Y)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (s : MovieStep X Y) : Prop :=
  (∀ d d', s.dart d d' ↔ CarriesDart F G Φ e d d') ∧
    (∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = e (F.loop j)) ∧
    (∀ j d', s.loopDart j d' ↔ G.comp d' = e (F.loop j)) ∧
    ∀ d j', s.dartLoop d j' ↔ (G.loop j' : Fin G.n) = e (F.comp d)

/-- The step `s` keeps what the frames `F` and `G` have in common: its darts in relation are
those that sit at the same point of the plane and leave it in the same direction, its free
loops in relation are those that stand for the same closed curve, and a free loop and a dart are
in relation when the closed curve of the loop meets the strand along the dart. -/
def TracksStatic (F : Frame X) (G : Frame Y) (s : MovieStep X Y) : Prop :=
  (∀ d d', s.dart d d' ↔
      F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d')) ∧
    (∀ j j', s.loop j j' ↔
      Set.range (F.diagram (F.loop j)) = Set.range (G.diagram (G.loop j'))) ∧
    (∀ j d', s.loopDart j d' ↔
      (Set.range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty) ∧
    ∀ d j', s.dartLoop d j' ↔
      (F.strand d ∩ Set.range (G.diagram (G.loop j'))).Nonempty

/-- The cobordism `E` from the frame `F` to the frame `G` is an isotopy of the plane, followed by
the step `s`: `E` is the trace of a smooth family of links each of which projects to a plane
diagram, so that no crossing appears or disappears.  The family ends at the link of `G` up to
the numbering of its components. -/
def IsIsotopyStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n),
    IsTrace F G E Φ e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t)) ∧
    TracksFamily F G Φ e s

/-- The cobordism `E` from the frame `F` to the frame `G` is one Reidemeister move, followed by the
step `s`. `E` is the trace of a smooth family of links which does not move the points of the first
link outside the vertical cylinder over a closed round disc and keeps its other points inside that
cylinder; the family ends at the link of `G` up to the numbering of its components. The move occurs
at one time `t₀`, strictly between `0` and `1`: at every other time from `0` to `1` the link of the
family is in general position, its vertical projection being a plane diagram, and at the time `t₀`
it is not. The diagram of the last link of the family is the diagram of the first one with a kink
added or removed, with one strand pushed over another or pulled back, or with a strand moved across
a crossing, inside that disc. The event at t₀ need not be elementary: two strands may overlap in
projection at t₀, so in a third move a crossing may jump across the third strand, and the step then
relates none of that crossing's darts. -/
def IsReidemeisterStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (D : Diagram.PlaneDiagram F.n) (c : EuclideanSpace ℝ (Fin 2))
    (r t₀ : ℝ),
    IsTrace F G E Φ e ∧ D.IsProjectionOf (Φ 1) ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ D' : Diagram.PlaneDiagram F.n, D'.IsProjectionOf (Φ t)) ↔ t ≠ t₀) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r))) ∧
    ((∃ i a b u v, F.diagram.AddsKink D c r i a b u v ∨ D.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z') ∧
    TracksFamily F G Φ e s

/-- The cobordism `E` from the frame `F` to the frame `G` is the birth of a circle, followed by
the step `s`.  Outside the vertical cylinder over a closed round disc with centre `c` and radius
`r > 0`, the cobordism is the product of the first link with the interval.  Inside that
cylinder it lies at a constant height `h` over the plane and it is a disc on which the time has
a minimum: there is a time `τ` before which it has no point there, and after which its level is
a round circle with centre `c`, of radius less than `r`. -/
def IsBirthStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r h τ : ℝ) (ρ : ℝ → ℝ), 0 < r ∧ 0 < τ ∧ τ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ‖Diagram.vertProj x - c‖ ^ 2 = ρ t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (t < τ → ρ t < 0) ∧ (τ < t → 0 < ρ t ∧ ρ t < r ^ 2)) ∧
    TracksStatic F G s

/-- The cobordism `E` from the frame `F` to the frame `G` is the death of a circle, followed by
the step `s`.  Outside the vertical cylinder over a closed round disc with centre `c` and radius
`r > 0`, the cobordism is the product of the first link with the interval.  Inside that
cylinder it lies at a constant height `h` over the plane and it is a disc on which the time has
a maximum: there is a time `τ` before which its level is a round circle with centre `c`, of
radius less than `r`, and after which it has no point there. -/
def IsDeathStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r h τ : ℝ) (ρ : ℝ → ℝ), 0 < r ∧ 0 < τ ∧ τ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ‖Diagram.vertProj x - c‖ ^ 2 = ρ t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (t < τ → 0 < ρ t ∧ ρ t < r ^ 2) ∧ (τ < t → ρ t < 0)) ∧
    TracksStatic F G s

/-- The curve `p² = γ q` runs through the square `[-1, 1]²`: the function `γ` is positive on
`[-1, 1]`, so that the curve consists of the two arcs `p = ± √(γ q)`, which cross the square
from its lower to its upper side. -/
def IsThroughProfile (γ : ℝ → ℝ) : Prop := ∀ q ∈ Set.Icc (-1 : ℝ) 1, 0 < γ q

/-- The curve `p² = γ q` is cut in the square `[-1, 1]²`: on `[-1, 1]` the function `γ` is
negative between two of its zeros and positive elsewhere, so that the curve consists of two
arcs, one with both ends on the lower side of the square and one with both ends on the upper
side. -/
def IsCutProfile (γ : ℝ → ℝ) : Prop :=
  ∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
    ∀ q ∈ Set.Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂)

/-- The cobordism `E` from the frame `F` to the frame `G` is a saddle, followed by the step `s`.
There is an affine bijection `e` of the plane, whose image of the closed square `[-1, 1]²` is
the region of the saddle.  Outside the vertical cylinder over that region, the cobordism is the
product of the first link with the interval.  Inside that cylinder it lies at a constant height
`h` over the plane, and in the coordinates `(p, q)` of the square its level at the time `t` is
the curve `p² = γ q t`, where `γ q t < 1`.  There is a time `τ` at which the level changes its
shape: on one side of `τ` the curve runs through the square, in two arcs from its lower to its
upper side, and on the other side of `τ` it is cut, in two arcs that turn back to the lower and
to the upper side.  Either shape may come first, so that a saddle seen backwards in time is a
saddle. -/
def IsSaddleStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h τ : ℝ) (γ : ℝ → ℝ → ℝ),
    0 < τ ∧ τ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1) t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (-1 : ℝ) 1, γ q t < 1) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, (t < τ → IsThroughProfile fun q => γ q t) ∧
        (τ < t → IsCutProfile fun q => γ q t)) ∨
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (t < τ → IsCutProfile fun q => γ q t) ∧
        (τ < t → IsThroughProfile fun q => γ q t)) ∧
    TracksStatic F G s

/-- The link cobordism `E` from the frame `F` to the frame `G` is the elementary cobordism of
the step `s`: according to the kind of `s`, it is the trace of an isotopy of the plane or of one
Reidemeister move, the birth of a circle, the death of a circle or a saddle, and the relations
of `s` between the darts and the free loops of the two codes are those that this elementary
cobordism gives. -/
def MovieStep.IsRealizedBy (s : MovieStep X Y) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) : Prop :=
  match s.kind with
  | .isotopy => IsIsotopyStep F G E s
  | .reidemeister => IsReidemeisterStep F G E s
  | .birth => IsBirthStep F G E s
  | .death => IsDeathStep F G E s
  | .saddle => IsSaddleStep F G E s

/-- The link cobordism `I` between the frames `F` and `G`, which show the same code, is a planar
isotopy: the trace of a smooth family of links each of which projects to a plane diagram, along
which every dart and every free loop of the code remains itself.  It is an isotopy of the plane
followed by the step that relates every dart and every free loop to itself and to nothing
else.  The two frames may number the components of their links differently. -/
def IsPlanarIsotopy (F G : Frame X) (I : LinkCobordism F.link G.link) : Prop :=
  IsIsotopyStep F G I (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)

/-- The link cobordism `E` from the frame `F` to the frame `G` shows the step `s`: apart from
planar isotopies, it is the elementary cobordism of `s`.  That is, `E` is isotopic, relative to
the boundary, to the stack of a planar isotopy from `F` to a frame `F'` of the same code, of an
elementary cobordism of `s` from `F'` to a frame `G'`, and of a planar isotopy from `G'` to
`G`. -/
def MovieStep.IsShownBy (s : MovieStep X Y) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) : Prop :=
  ∃ (F' : Frame X) (G' : Frame Y) (I : LinkCobordism F.link F'.link)
    (E' : LinkCobordism F'.link G'.link) (I' : LinkCobordism G'.link G.link),
    IsPlanarIsotopy F F' I ∧ s.IsRealizedBy F' G' E' ∧ IsPlanarIsotopy G' G I' ∧
      E.IsotopicB ((I.stack E').stack I')

/-- The link cobordism `E` from the frame `F` to the frame `G` is a piece of the step `s`: it is
equal to the stack of a planar isotopy from `F` to a frame `F'` of the same code, of an
elementary cobordism of `s` from `F'` to a frame `G'`, and of a planar isotopy from `G'` to `G`.
So `s` is shown by exactly the cobordisms isotopic to one of its pieces. -/
def MovieStep.IsPiece (s : MovieStep X Y) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) : Prop :=
  ∃ (F' : Frame X) (G' : Frame Y) (I : LinkCobordism F.link F'.link)
    (E' : LinkCobordism F'.link G'.link) (I' : LinkCobordism G'.link G.link),
    IsPlanarIsotopy F F' I ∧ s.IsRealizedBy F' G' E' ∧ IsPlanarIsotopy G' G I' ∧
      E = (I.stack E').stack I'

end Steps

/-- The link cobordism `S` is cut exactly at the links of the frames `F₀`, `J`, `F₁` into the
pieces of the movie `m`: the surface itself, and not only its class, is the stack of these pieces,
so that the links of the frames are levels of `S`.  A movie without a step has one frame and `S`
is the product cobordism of its link.  The piece of a step is a planar isotopy, followed by an
elementary cobordism of that step, followed by a planar isotopy, so that the piece has one event
at most.  A surface that is cut in this way shows the movie `m`, with the frames as levels. -/
def Movie.IsCutExactly : {X Z : Σ P : Diagram.PD, P.Orientation} → Movie X Z →
    (F₀ : Frame X) → List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y) → (F₁ : Frame Z) →
    LinkCobordism F₀.link F₁.link → Prop
  | _, _, @Quiver.Path.nil _ movieQuiver _, F₀, J, F₁, S =>
    J = [] ∧ ∃ h : F₀ = F₁, S = h ▸ LinkCobordism.cylinder F₀.link
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) s, F₀, J, F₁,
      S =>
    J = [] ∧ MovieStep.IsPiece s F₀ F₁ S
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ m s') s,
      F₀, J, F₁, S =>
    ∃ (J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (G : Frame _)
      (S₁ : LinkCobordism F₀.link G.link) (E : LinkCobordism G.link F₁.link),
      J = J' ++ [⟨_, G⟩] ∧
        Movie.IsCutExactly (@Quiver.Path.cons _ movieQuiver _ _ _ m s') F₀ J' G S₁ ∧
        MovieStep.IsPiece s G F₁ E ∧ S = S₁.stack E

/-- The movie `m`, shown by the sequence of frames `F₀`, `J`, `F₁`, presents the link cobordism
`S` between the links of `F₀` and `F₁`: `S` can be moved, by an isotopy relative to the boundary,
to a cobordism `S'` whose movie is `m` with these frames, as a surface is moved into generic
position.  That is, `S'` is cut exactly at the links of the frames, which are levels of `S'` at
increasing times, into pieces, and each piece is a single event, or none, apart from planar
isotopies: an isotopy of the plane, one Reidemeister move, a birth, a death or a saddle, one piece
for each step of the movie, in their order.

The frame `F₀` shows the first code of the movie, the frame `F₁` its last code, and the list `J`
consists of the frames between them, each with the code that it shows: one frame for every code
of the movie between the first and the last, in their order.  A movie without a step has a
single frame: `J` is empty, `F₁` is `F₀`, and `S'` is the product cobordism of the link of that
frame, in which nothing happens.  The components of these links are numbered; an isotopy of the
plane and a Reidemeister move end at the link of the next frame up to the numbering of its
components, so that a planar isotopy may renumber them.  No bound is put on the isotopy from `S`
to `S'`; a cobordism that is itself cut exactly at the frames is presented by the movie, and so
is every cobordism isotopic to it relative to the boundary.

See more: rasmussen-slice-genus p.9
See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.30
See more: clark-morrison-walker-functoriality p.15
Convention: sources differ on S's isotopy: small in p.10164, any in the quotient Cob4/i by isotopies and in entries p.10163; any size rel boundary is taken, so m presents S's class. Frames are links with `Diagram.PD` codes placed, chained by step records; ≤ 1 event a step; flat births, deaths, saddles. -/
def Movie.Represents {X Z : Σ P : Diagram.PD, P.Orientation} (m : Movie X Z) (F₀ : Frame X)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) : Prop :=
  ∃ S' : LinkCobordism F₀.link F₁.link, S.IsotopicB S' ∧ m.IsCutExactly F₀ J F₁ S'

/-- A movie without a step presents a cobordism exactly when it lists no frame between its ends,
the two ends are one frame, and the cobordism is isotopic to the product of the link of that
frame with the interval of the times. -/
theorem Movie.represents_nil {X : Σ P : Diagram.PD, P.Orientation} (F₀ F₁ : Frame X)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y))
    (S : LinkCobordism F₀.link F₁.link) :
    (Movie.nil X).Represents F₀ J F₁ S ↔
      J = [] ∧ ∃ h : F₀ = F₁, S.IsotopicB (h ▸ LinkCobordism.cylinder F₀.link) := by
  simp only [Movie.Represents, Movie.IsCutExactly]
  constructor
  · rintro ⟨S', hS, hJ, h, rfl⟩
    exact ⟨hJ, h, hS⟩
  · rintro ⟨hJ, h, hS⟩
    exact ⟨_, hS, hJ, h, rfl⟩

/-- A movie of one step, with its two frames, presents a cobordism exactly when there is no frame
between the two and the cobordism shows the step. -/
theorem Movie.represents_single {X Y : Σ P : Diagram.PD, P.Orientation} (s : MovieStep X Y)
    (F₀ : Frame X) (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Y)
    (S : LinkCobordism F₀.link F₁.link) :
    ((Movie.nil X).snoc s).Represents F₀ J F₁ S ↔ J = [] ∧ s.IsShownBy F₀ F₁ S := by
  simp only [Movie.Represents, Movie.IsCutExactly]
  constructor
  · rintro ⟨S', hS, hJ, F', G', I, E, I', h₁, h₂, h₃, rfl⟩
    exact ⟨hJ, F', G', I, E, I', h₁, h₂, h₃, hS⟩
  · rintro ⟨hJ, F', G', I, E, I', h₁, h₂, h₃, hS⟩
    exact ⟨_, hS, hJ, F', G', I, E, I', h₁, h₂, h₃, rfl⟩

/-- A movie with at least one step, followed by one more step, presents a cobordism exactly when
its last frame between the ends is a frame `G` of the last but one code and the cobordism is
isotopic to the stack of a cobordism that the movie without its last step presents, up to `G`,
and of a cobordism that shows the last step. -/
theorem Movie.represents_snoc_snoc {W X Y Z : Σ P : Diagram.PD, P.Orientation} (m : Movie W X)
    (s' : MovieStep X Y) (s : MovieStep Y Z) (F₀ : Frame W)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) :
    ((m.snoc s').snoc s).Represents F₀ J F₁ S ↔
      ∃ (J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (G : Frame Y)
        (S₁ : LinkCobordism F₀.link G.link) (E : LinkCobordism G.link F₁.link),
        J = J' ++ [⟨Y, G⟩] ∧ (m.snoc s').Represents F₀ J' G S₁ ∧ s.IsShownBy G F₁ E ∧
          S.IsotopicB (S₁.stack E) := by
  simp only [Movie.Represents, Movie.IsCutExactly]
  constructor
  · rintro ⟨S', hS, J', G, S₁, _, hJ, hcut, ⟨F', G', I, E, I', h₁, h₂, h₃, rfl⟩, rfl⟩
    exact ⟨J', G, S₁, _, hJ, ⟨S₁, FurtherTheory.isotopicB_self _, hcut⟩,
      ⟨F', G', I, E, I', h₁, h₂, h₃, FurtherTheory.isotopicB_self _⟩, hS⟩
  · rintro ⟨J', G, S₁, T, hJ, ⟨S₁', hS₁, hcut⟩, ⟨F', G', I, E, I', h₁, h₂, h₃, hT⟩, hS⟩
    exact ⟨_, FurtherTheory.isotopicB_compose (FurtherTheory.isotopicB_compose hS
      (hS₁.stack_left T)) (hT.stack_right S₁'),
      J', G, S₁', _, hJ, hcut, ⟨F', G', I, E, I', h₁, h₂, h₃, rfl⟩, rfl⟩

end Knot
