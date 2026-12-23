/-
The map that a movie of link diagrams induces on homology under an additive functor.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.MovieMap

/-!
# The map of a movie on homology

A movie of oriented link diagrams, a sequence of Reidemeister moves, births, deaths and saddles,
induces a chain map between the formal Khovanov complexes of its first and of its last diagram.
An additive functor `F` from `Cob³/l(∅)` to an abelian category makes complexes with homology of
the formal complexes, and of the chain map of the movie a morphism between the homology objects.

## Main definitions

* `BarNatan.Movie.homologyMap F so m r`: the morphism `Hʳ(F Kh(m))` from `Hʳ(F Kh(X))` to
  `Hʳ(F Kh(Y))` that the movie `m` from `X` to `Y` induces under `F` in degree `r`.
-/

open CategoryTheory

namespace BarNatan

variable {A : Type*} [Category A] [Abelian A]

/-- The **map on homology induced by a movie** `m` of oriented link diagrams under an additive
functor `F` from `Cob³/l(∅)` to an abelian category `A`, in homological degree `r`: the morphism
`Hʳ(F Kh(m))` from `Hʳ(F Kh(X))` to `Hʳ(F Kh(Y))`, where `X` is the first and `Y` the last
diagram of `m`.

The functor `F` is extended to formal direct sums, which it sends to direct sums in `A`, and
applied to the chain objects and to the differentials of a formal complex.  This makes a complex
in `A` of the formal Khovanov complex `Kh(Z)` of a diagram `Z`, with the homology `Hʳ(F Kh(Z))`
in degree `r`, and a chain map of the chain map `Kh(m)` of the movie, which is the composite of
the chain maps of its steps in their order: for a Reidemeister move the chain map of the
invariance proof, for a birth, a death or a saddle the chain map of that cobordism.  The value is
the morphism that this chain map induces on the homology in degree `r`.

See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.30
Convention: the value is taken on a movie, a chosen sequence of steps, and not on the cobordism that the movie presents; `F` is defined on `Cob3l 0`, and the states of a diagram `Z` are ordered by `so Z`, as `BarNatan.Movie.map` asks. -/
noncomputable def Movie.homologyMap (F : Cob3l 0 ⥤ A) [F.Additive]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    (homology F r).obj ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ ⟶
      (homology F r).obj ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩ :=
  (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map (m.map so))

end BarNatan
