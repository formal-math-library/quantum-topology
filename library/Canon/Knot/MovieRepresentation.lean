/-
Movie representations of link cobordisms: lists of frames with one event between any two.
-/
import Canon.Knot.Movie

/-!
# Movie representations of link cobordisms

The last coordinate of `ℝ³ × [0, 1]` is the time, and `ℝ³` is projected to the plane along the
vertical direction.  A representation of a link cobordism `S` is a finite sequence of plane
diagrams of oriented links: the diagrams of the levels, at finitely many times from `0` to `1`,
of a surface isotopic to `S`, chosen so that between any two consecutive times the surface makes
exactly one event, a Reidemeister move, the birth of a circle, the death of a circle or a
saddle, and is a planar isotopy of the diagrams otherwise.

A movie in the sense of `Knot.Movie` is a chain of codes with a record of each step, and
`Knot.Movie.Represents` says that it presents a cobordism with given frames; a step of such a
movie may also be a mere isotopy of the plane, with no event.  Here the records of the steps
are forgotten and every step has to be an event: a representation is the list of frames alone.

## Main definitions

* `Knot.IsMovieRepresentation F₀ J F₁ S`: the frames `F₀`, those of the list `J`, and `F₁`, in
  this order, are a representation of the link cobordism `S`.
-/

namespace Knot

/-- Every step of the movie is an event: none of its steps is of the kind `MoveKind.isotopy`, so
that each of them is a Reidemeister move, the birth of a circle, the death of a circle or a
saddle.  The movie without a step has this property. -/
def Movie.IsEventful : {X Z : Σ P : Diagram.PD, P.Orientation} → Movie X Z → Prop
  | _, _, @Quiver.Path.nil _ movieQuiver _ => True
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s =>
    Movie.IsEventful m ∧ s.kind ≠ MoveKind.isotopy

/-- The finite sequence of frames that begins with `F₀`, goes on with the frames of `J` and ends
with `F₁` is a representation, also called a movie, of the link cobordism `S` from the link of
`F₀` to the link of `F₁`.  A frame is a link whose vertical projection is a link diagram, with
an oriented code placed on that diagram.

The condition is that some movie presents `S` with these frames, has at least one step and has
only events for steps: there is a chain of steps between the codes that the frames show, one step
from each frame to the next, each of them one Reidemeister move, the birth of a circle, the death of a circle or a
saddle, and none a mere isotopy of the plane, such that `S` is cut, up to isotopy relative to
the boundary, at the links of the frames into pieces, each of which is the elementary cobordism
of its step apart from planar isotopies.  So the piece of the surface between two consecutive
frames makes exactly one event, and apart from that event the second diagram comes from the
first by a planar isotopy.

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.3
See more: bar-natan-tangles-cobordisms p.2
Convention: a diagram of the sequence is a frame: a link above its diagram, with a code `Diagram.PD` placed on it; the two end frames are given apart from the list between them, so there is at least one event; the surface is taken up to isotopy relative to the boundary; births, deaths and saddles are flat. -/
def IsMovieRepresentation {X Z : Σ P : Diagram.PD, P.Orientation} (F₀ : Frame X)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) : Prop :=
  ∃ m : Movie X Z, 0 < @Quiver.Path.length _ movieQuiver _ _ m ∧ m.IsEventful ∧
    m.Represents F₀ J F₁ S

end Knot
