/-
The chain maps that the Khovanov bracket attaches to the movies of link diagrams.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.MovieNoJunk

/-!
# The Khovanov bracket on movies

Every step of a movie of oriented link diagrams induces a chain map between the Khovanov
brackets of the two diagrams, regarded within `Kob`, and a movie induces the composite of the
chain maps of its steps.  These are morphisms of `Kob(∅)`, the category of formal complexes over
the additive closure of `Cob3l 0`: chain maps, not classes of chain maps modulo homotopy.

## Main definitions

* `BarNatan.MovieStep.map`: the chain map of a step, the chain map `BarNatan.bracketMap` with
  the entries `BarNatan.MovieStep.entry`.
* `BarNatan.Movie.map`: the composite of the chain maps of the steps of a movie.
-/

open CategoryTheory

namespace BarNatan

/-- The chain map of a step of a movie, a morphism of `Kob(∅)` between the Khovanov brackets of
the diagram before the step and of the diagram after it, regarded within `Kob`: the chain map
with the entries of the step.  That these entries commute with the differentials is the theorem
`BarNatan.MovieStep.isChainMap_entry`, proved for every step; a step carries no proof.  The
crossings are ordered by their numbers and the states by `so` and `so'`. -/
noncomputable def MovieStep.map {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (so : LinearOrder (Fin X.numCrossings → Bool))
    (so' : LinearOrder (Fin Y.numCrossings → Bool)) :
    (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so') :=
  bracketMap X Y so so' σ.entry (MovieStep.isChainMap_entry σ : IsChainMap X Y σ.entry)

/-- The **chain map of a movie**, a morphism of `Kob(∅)`, the category of formal complexes over
the additive closure of `Cob3l 0` and their chain maps, between the Khovanov brackets of its
first and of its last diagram, regarded within `Kob`: the composite of the chain maps of its
steps, and the identity for the movie without steps.  The chain map of a step is the chain map
whose matrix entries are the entries of the step: for a Reidemeister move the chain map
inducing the homotopy equivalence between the brackets of its two sides, for a birth, a death or
a saddle the cup, the cap or the saddle applied in every smoothing, each inside the small disk
of the step.  The crossings of every code are ordered by their numbers, and the states of the
code `Z` by `so Z`.

See more: bar-natan-tangles-cobordisms p.30
Convention: a cobordism is given by a movie, a sequence of steps, and the value is the composite along it; that the entries of a step commute with the differentials is a theorem about every step, not data of the step; the value depends on the orders `so` only up to the reordering isomorphisms. -/
noncomputable def Movie.map
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y →
      ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)) ⟶
        (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y)))
  | _, @Quiver.Path.nil _ movieQuiver _ => 𝟙 _
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => Movie.map so m ≫ σ.map (so _) (so _)

end BarNatan
