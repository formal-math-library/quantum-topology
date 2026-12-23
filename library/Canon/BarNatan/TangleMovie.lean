/-
Movies of tangle diagrams: the elementary string interactions inside an oriented tangle diagram
with ends, and finite sequences of them.
-/
import Canon.BarNatan.MovieCode

/-!
# Movies of tangle diagrams

A cobordism between two tangle diagrams in a disk with the same ends is seen as a movie whose
frames are tangle diagrams with these ends, each obtained from the one before by an elementary
string interaction somewhere inside the disk.  Movies of link diagrams (`BarNatan.Movie`) are the
case without ends.

## Main definitions

* `BarNatan.TangleStep`: one elementary string interaction inside an oriented tangle diagram, or a
  relabelling of its record.
* `BarNatan.TangleMovie`: finite sequences of such steps.
* `BarNatan.TangleMovie.degree`: the degree of the cobordism that a movie presents.
* `BarNatan.Movie.toTangle`: a movie of link diagrams as a movie of tangle diagrams without ends.
-/

namespace BarNatan

/-- One step of a movie of oriented tangle diagrams with the ends `s`, from a record `X` of one
frame to a record `Y` of the next one:

* `act`: the elementary string interaction `σ` takes place in a small disk inside the tangle
  diagram.  This disk is the hole `0` of an oriented planar arc diagram `D` whose outer circle
  carries the ends `s`, and the diagrams `T j` in the other holes of `D` are the same before and
  after.  The numberings `J` and `J'` of the regions and the orders `ν` and `ν'` of the closed
  curves through the seams belong to the records of the two frames;
* `relabel`: the frame stays the same and its record is relabelled: `e` renumbers the crossings,
  `r c` rotates the numbers of the darts at the crossing `c`, and `π` renumbers the closed curves
  without crossings.

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.30
Convention: the ends of the frames are fixed points of the boundary circle, so that a step changes the diagram inside the disk only; a step without ends is a `MovieStep`. -/
inductive TangleStep {s : List Bool} : OrientedTangleDiagram s → OrientedTangleDiagram s → Type
  | act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
      {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
      (T : ∀ j, OrientedTangleDiagram (ss j))
      {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
      (hJ : D.IsRegionGluing (withActive L T) J)
      {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
      (hJ' : D.IsRegionGluing (withActive L' T) J') :
      TangleStep (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
  | relabel {X Y : OrientedTangleDiagram s} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
      (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
      (h : X.IsRelabelling Y e r π) : TangleStep X Y

/-- The quiver of movies of oriented tangle diagrams with the ends `s`: its vertices are the
records of the diagrams and its arrows are the steps. -/
abbrev tangleMovieQuiver (s : List Bool) : Quiver (OrientedTangleDiagram s) := ⟨TangleStep⟩

/-- A **movie of tangle diagrams** from `X` to `Y`, two oriented tangle diagrams with the same
ends: a path from `X` to `Y` in the quiver of steps, that is, a finite sequence of frames with
these ends, from `X` to `Y`, and of steps between consecutive frames.

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.32 -/
abbrev TangleMovie {s : List Bool} (X Y : OrientedTangleDiagram s) : Type :=
  @Quiver.Path _ (tangleMovieQuiver s) X Y

namespace TangleMovie

variable {s : List Bool}

/-- The movie without steps. -/
abbrev nil (X : OrientedTangleDiagram s) : TangleMovie X X :=
  @Quiver.Path.nil _ (tangleMovieQuiver s) X

/-- The movie `m` followed by the step `σ`. -/
abbrev snoc {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (σ : TangleStep Y Z) :
    TangleMovie X Z :=
  @Quiver.Path.cons _ (tangleMovieQuiver s) _ _ _ m σ

/-- The **degree** of the cobordism of tangle diagrams that a movie presents, its Euler
characteristic minus half the number of the ends: the cylinder over the first frame has degree
`0`, every birth and every death of a circle adds a disk and so `1`, every saddle adds a band and
so `-1`, and the Reidemeister moves change nothing.

See more: bar-natan-tangles-cobordisms p.33
See more: bar-natan-tangles-cobordisms p.26 -/
def degree {X : OrientedTangleDiagram s} : ∀ {Y : OrientedTangleDiagram s}, TangleMovie X Y → ℤ
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ => 0
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m (.relabel _ _ _ _) => degree m
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m (.act _ σ _ _ _ _ _ _ _) =>
    degree m + match σ.kind with
      | .birth => 1
      | .death => 1
      | .saddle => -1
      | _ => 0

end TangleMovie

/-- A step of a movie of link diagrams as a step of a movie of tangle diagrams without ends. -/
def MovieStep.toTangle {X Y : OrientedTangleDiagram []} : MovieStep X Y → TangleStep X Y
  | .act D σ T J ν hJ J' ν' hJ' => .act D σ T J ν hJ J' ν' hJ'
  | .relabel e r π h => .relabel e r π h

/-- A movie of link diagrams as a movie of tangle diagrams without ends, with the same frames and the
same steps. -/
def Movie.toTangle {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []},
    Movie X Y → TangleMovie X Y
  | _, @Quiver.Path.nil _ movieQuiver _ => TangleMovie.nil _
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => (Movie.toTangle m).snoc σ.toTangle

end BarNatan
