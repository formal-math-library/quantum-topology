/-
The Khovanov functor on movies of link diagrams.
-/
import Canon.BarNatan.MovieMap
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# The Khovanov functor on movies

The source defines `Kh : Cob⁴(∅) → Kob(∅)` on the link diagrams and on the generating
cobordisms, the Reidemeister moves, the births, the deaths and the saddles, each inside a small
disk of a diagram, and on every other cobordism by composing the values on the generators.
Here this is the functor on the category of movies, the sequences of generators between
link diagrams, that sends a diagram to its Khovanov bracket and a step to its chain map.

## Main definitions

* `BarNatan.movieFunctor`: the Khovanov functor from the category of movies of oriented link
  diagrams to `Kob(∅)`.
-/

open CategoryTheory

namespace BarNatan

attribute [local instance] movieQuiver

/-- The **Khovanov functor** `Kh : Cob⁴(∅) → Kob(∅)`, on movies: the functor from the category
of movies of oriented link diagrams, whose objects are the records of the diagrams and whose
morphisms are the movies, to the category `Kob(∅)` of formal complexes over the additive closure
of `Cob3l 0` and their chain maps, that is given on the diagrams and on the generators as
follows, and on every movie by composing the values on its steps.

* A diagram `X` is sent to its Khovanov bracket, for the order of its crossings by their numbers
  and the order `so X` of its states, regarded within `Kob(∅)`.
* A Reidemeister move inside a small disk of a diagram is sent to the chain map that the proof
  of the invariance of the bracket builds as the homotopy equivalence between the brackets of
  the diagrams before and after the move, placed into the diagram by the planar algebra
  operation.
* A birth, a death and a saddle inside a small disk are sent to the chain maps that are, in
  every smoothing, the cup, the cap and the saddle inside the disk and the product cobordism
  outside it.
* A step that only relabels the record of a diagram is sent to the isomorphism of complexes
  that the relabelling induces.

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
Convention: the source gives `Kh` on the generating cobordisms and their composites, so a morphism of `Cob⁴(∅)` is a movie, a sequence of these; no relation between movies is imposed: that isotopic movies get equal values up to sign and homotopy is a later theorem; complexes ungraded, states ordered by `so`. -/
noncomputable def movieFunctor
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    Paths (OrientedTangleDiagram []) ⥤ Kom (Mat_ (Cob3l 0)) :=
  Paths.lift
    { obj := fun X => (toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))
      map := fun σ => σ.map (so _) (so _) }

end BarNatan
