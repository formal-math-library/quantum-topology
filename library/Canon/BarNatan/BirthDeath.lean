/-
The chain maps that the Khovanov bracket attaches to the birth and to the death of a circle.
-/
import Canon.BarNatan.MovieMap

/-!
# `Kh` on the birth and on the death of a circle

Two of the elementary string interactions between link diagrams change no crossing: a small
circle without crossings appears in a disk that the diagram does not meet, or such a circle
disappears.  The functor `Kh` sends the first to the chain map which, in every smoothing, adds
a disk bounded by the new circle to the product cobordism over the smoothing, and the second to
the chain map which closes the circle off by a disk in the same way.

## Main definitions

* `BarNatan.khBirthDeath`: the chain map of the birth or of the death of a circle, between the
  Khovanov brackets of the link diagram without the circle and of the diagram with it.
-/

open CategoryTheory

namespace BarNatan

/-- The step `σ` of a movie is the birth or the death of a circle.  For a birth, a circle
without crossings, running in the direction `b`, appears in a small disk inside the diagram
which the diagram does not meet, that is in the hole `0` of an oriented planar arc diagram `D`
whose other holes contain the diagram, the pieces `T j`: the step leads from the composite of
`D` with the empty diagram and the `T j` to the composite of `D` with the circle and the `T j`.
For a death, the circle disappears: the step leads from the composite with the circle to the
composite with the empty diagram.  The two composites are recorded with any numberings of
their regions and any orders of their closed curves through the seams. -/
def khBirthDeath.IsBirthOrDeath {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : Prop :=
  ∃ (d : ℕ) (ss : Fin d → List Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) []) (b : Bool)
    (T : ∀ j, OrientedTangleDiagram (ss j)) (m : ℕ) (J : _) (ν : _) (hJ : _) (m' : ℕ)
    (J' : _) (ν' : _) (hJ' : _),
    (⟨X, Y, σ⟩ : Σ X Y : OrientedTangleDiagram [], MovieStep X Y) =
        ⟨_, _, .act (m := m) (m' := m') D (.birth b) T J ν hJ J' ν' hJ'⟩ ∨
      (⟨X, Y, σ⟩ : Σ X Y : OrientedTangleDiagram [], MovieStep X Y) =
        ⟨_, _, .act (m := m') (m' := m) D (.death b) T J' ν' hJ' J ν hJ⟩

/-- **`Kh` of the birth and of the death of a circle**, the cap and the cup, each a change of
an existing link diagram.

The step `σ` of a movie leads from the record `X` of an oriented link diagram in a based disk
to the record `Y` of the next, and is the birth or the death of a circle: a small disk inside
the diagram, which the diagram does not meet, receives a circle without crossings, running
either way, or the diagram loses such a circle that lies alone in a small disk.  The two
diagrams have the same crossings with the same signs, and the smoothings of one are the
smoothings of the other together with the circle.

The value is the chain map, a morphism of `Kob(∅)`, from the Khovanov bracket of `X` to the
bracket of `Y` that the movie with the only step `σ` induces.  For a birth, its matrix entry
between two states that agree at all crossings is, with no sign, the product cobordism over
the smoothing outside the small disk together with a disk bounded by the new circle; for a
death it is the product cobordism together with a disk bounded by the circle that disappears.
The entries between states that differ at a crossing are zero.

See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.31
Convention: the empty addition to an existing link diagram is the empty hole `0` of the planar arc diagram of the step, whose other holes hold the rest of the diagram; `X` and `Y` are records with any numberings of regions and closed curves; `so` orders the states of every diagram. -/
noncomputable def khBirthDeath
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (_ : khBirthDeath.IsBirthOrDeath σ) :
    (toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y)) :=
  Movie.map so ((Movie.nil X).snoc σ)

end BarNatan
