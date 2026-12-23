/-
The map of complexes that a movie of link diagrams induces under an additive functor.
-/
import Canon.BarNatan.KobLift
import Canon.BarNatan.MovieMap

/-!
# The map of complexes of a movie

An additive functor `F` from `Cob³/l(∅)` to an abelian category `A`, such as Khovanov's
topological field theory, makes a complex `C(D)` in `A` of the formal Khovanov complex of an
oriented link diagram `D`.  A movie `J` of link diagrams, a sequence of Reidemeister moves,
births, deaths and saddles from a diagram `J₀` to a diagram `J₁`, then induces a chain map
`φ_J` from `C(J₀)` to `C(J₁)`: the composite, in the order of the movie, of the chain maps of
its steps.

## Main definitions

* `BarNatan.Movie.complexMap F so m`: the chain map `φ_m` from `C(X)` to `C(Y)` that the movie
  `m` from `X` to `Y` induces under `F`.
-/

open CategoryTheory

namespace BarNatan

variable {A : Type 1} [Category.{0} A] [Abelian A]

/-- The **map of complexes `φ_J` of a movie** `J` of oriented link diagrams under an additive
functor `F` from `Cob³/l(∅)` to an abelian category `A`: the chain map from the complex `C(X)`
of the first diagram `X` of the movie to the complex `C(Y)` of its last diagram `Y`.

The complex `C(D)` of a diagram `D` is the complex in `A` that `F` makes of the formal Khovanov
complex of `D`: the functor is extended to formal direct sums and applied to the chain objects
and to the differentials.  Every step of the movie has its chain map between the formal
complexes of the diagram before it and of the diagram after it: for a Reidemeister move the
chain map of the invariance proof, for a birth, a death or a saddle the chain map of that
cobordism.  The value is the composite, in the order of the movie, of what `F` makes of these
chain maps, and the identity for the movie without steps: it is the image of the chain map
`BarNatan.Movie.map` of the movie under the extension `BarNatan.kobLift F` of `F` to formal
complexes.

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.30
Convention: the complex `C(D)` of a diagram is the complex that an additive functor `F` from `Cob3l 0` to an abelian category makes of the formal Khovanov complex of `D`, Khovanov's own being that of his field theory; the value is taken on a movie, the states of a diagram `Z` ordered by `so Z`. -/
noncomputable def Movie.complexMap (F : Cob3l 0 ⥤ A) [F.Additive]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    (kobLift F).obj ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) ⟶
      (kobLift F).obj ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) :=
  (kobLift F).map (m.map so)

end BarNatan
