/-
The movie of a link cobordism in generic position.
-/
import Canon.Knot.Movie

/-!
# The movie of a surface

A movie presents a link cobordism in the sense of `Knot.Movie.Represents` if an isotopy relative to the
boundary brings the surface into generic position and then the movie is seen on it.  This file names
what is seen then, on the surface itself: isotopies that have to leave a part of the surface at rest are
compared with it.

## Main definitions

* `FurtherNotions.IsMovieOf`: a movie is the movie of a link cobordism.
-/

open Knot

namespace FurtherNotions

/-- The movie `m`, with the frames `F₀`, `J`, `F₁`, is **the movie of the link cobordism** `S`.  The links
of the frames are levels of the surface `S`, at increasing times
(`FurtherNotions.IsMovieOf.exists_levels`).  Between two consecutive ones the surface consists of an
isotopy of the plane, of the elementary cobordism of the step of `m` there, which is one
Reidemeister move, a birth, a death, a saddle or again an isotopy of the plane, and of a last
isotopy of the plane.  The movie without a step is that of the product of its link with the times.
Every link cobordism between frames is isotopic, relative to the boundary, to one that has a movie
(`FurtherNotions.exists_isMovieOf`).

See more: bar-natan-tangles-cobordisms p.30
Convention: frames are links with codes placed on their diagrams; births, deaths and saddles are flat; isotopies of the plane, which change no diagram, may precede and follow every event; the last frame before the end is the level at the time `1 / 2`, the one before it that at `1 / 4`, and so on, which a change of the times achieves. -/
def IsMovieOf {X Z : Σ P : Diagram.PD, P.Orientation} (m : Movie X Z) (F₀ : Frame X)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) : Prop :=
  m.IsCutExactly F₀ J F₁ S

end FurtherNotions
