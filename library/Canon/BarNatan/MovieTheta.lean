/-
The map that a movie of link diagrams induces on the bigraded Khovanov homology over a ring.
-/
import Canon.BarNatan.MovieHomology
import Canon.Lemmas.BarNatan.KhovanovTQFTOver
import Canon.Lemmas.BarNatan.MovieThetaDegree

/-!
# The map of a movie on the bigraded Khovanov homology

Over a commutative ring `R`, Khovanov's topological field theory makes a complex of graded
`R`-modules of the formal Khovanov complex of an oriented link diagram `D`: the Khovanov complex
`C(D)` over `R`.  Its homology in degree `i` is the direct sum of the submodules `H^{i,j}(D)` of
the classes of the cycles of degree `j`.  A movie of link diagrams induces a chain map between
the complexes of its first and of its last diagram, and the map that this chain map induces on
the homology raises the second degree by the Euler characteristic of the surface that the movie
sweeps out: a birth and a death contribute `1`, a saddle `-1`, and the Reidemeister moves and
the relabellings nothing.

## Main definitions

* `BarNatan.Movie.eulerChar m`: the Euler characteristic of the surface swept out by the movie
  `m`.
* `BarNatan.Movie.homologyMap_mem R so m i j`: the map that `m` induces on homology carries the
  classes of degree `j` to classes of degree `j + χ`.
* `BarNatan.Movie.theta R so m i j`: the homomorphism `θ_m` from `H^{i,j}(X)` to
  `H^{i,j+χ}(Y)` that the movie `m` from `X` to `Y` induces over `R`.

## Implementation notes

The field theory over `R`, `BarNatan.khovanovTQFTOver R`, and the submodules
`BarNatan.khovanovHomologyPartOver R D lo so i j`, the groups `H^{i,j}(D)` over `R`, are in
`Canon.Lemmas.BarNatan.KhovanovTQFTOver`.
-/

open CategoryTheory

namespace BarNatan

/-- The Euler characteristic of the surface swept out by an elementary string interaction,
relative to the product surface: `1` for the birth and for the death of a circle, a disk; `-1`
for a saddle; `0` for a Reidemeister move, which sweeps out a product. -/
noncomputable def LocalStep.eulerChar {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') : ℤ :=
  σ.rec (motive := fun _ _ _ => ℤ)
    (r1 := fun _ _ => 0) (r1Inv := fun _ _ => 0)
    (r2 := fun _ _ => 0) (r2Inv := fun _ _ => 0)
    (r3 := fun _ _ _ _ => 0) (r3Inv := fun _ _ _ _ => 0)
    (birth := fun _ => 1) (death := fun _ => 1)
    (saddle := fun _ => -1)

/-- The contribution of a step of a movie to the Euler characteristic of the surface that the
movie sweeps out: that of its elementary string interaction, and `0` for a relabelling. -/
noncomputable def MovieStep.eulerChar : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → ℤ
  | _, _, .act _ σ _ _ _ _ _ _ _ => σ.eulerChar
  | _, _, .relabel _ _ _ _ => 0

/-- The Euler characteristic `χ(S)` of the surface `S` that a movie sweeps out, a link cobordism
from its first to its last diagram: the number of the births and of the deaths of circles minus
the number of the saddles among its steps. -/
noncomputable def Movie.eulerChar {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y → ℤ
  | _, @Quiver.Path.nil _ movieQuiver _ => 0
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => Movie.eulerChar m + σ.eulerChar

/-- **The induced map shifts the second degree by the Euler characteristic**, over every
commutative ring `R`: the homomorphism that a movie from `X` to `Y` induces on `Hⁱ` carries the
classes of `H^{i,j}(X)` to classes of `H^{i,j+χ}(Y)`. -/
theorem Movie.homologyMap_mem (R : Type) [CommRing R]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    ∀ x ∈ khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j,
      (Movie.homologyMap (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) so m
        i).hom x ∈ khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + m.eulerChar) :=
  Movie.homologyMap_mem_of_steps R so (fun _ _ σ => σ.eulerChar) (fun _ _ m => Movie.eulerChar m)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ σ => by
      cases σ with
      | act D σ T J ν hJ J' ν' hJ' =>
        exact D.actEntry_mem_homogeneous σ.entry T J ν hJ J' ν' hJ' σ.eulerChar
          (LocalStep.entry_mem_homogeneous σ)
      | relabel e r π h =>
        exact fun a a' => (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸
          relabelEntry_mem_homogeneous e r π h a a')
    m i j

/-- The **induced map `θ_J` on Khovanov homology** over a commutative ring `R` of a movie `J` of
oriented link diagrams from `X` to `Y`: for integers `i` and `j`, the `R`-linear map from
`H^{i,j}(X)` to `H^{i,j+χ(S)}(Y)` that the chain map `φ_J` of the movie induces, where `χ(S)` is
the Euler characteristic of the surface `S` that the movie sweeps out.

The steps of a movie are Khovanov's four Reidemeister moves (a left-twisted or right-twisted
curl added or removed, `LocalStep.r1` and `r1Inv` for either crossing; the tangency move, `r2`
and `r2Inv`; the triple point move, `r3` and `r3Inv`), births, deaths and fusions (`saddle`)
inside any diagram, and relabellings.  `C(D)` is the complex that Khovanov's topological field
theory over `R` makes of the formal Khovanov complex of `D`, and `H^{i,j}(D)` is the submodule
`BarNatan.khovanovHomologyPartOver` of the classes of the cycles of degree `j` in its homology
in degree `i`.  The value is the restriction to `H^{i,j}(X)` of the homomorphism that `φ_J`, the
image under the field theory of the composite of the chain maps of the steps, induces on the
homology in degree `i`; by `BarNatan.Movie.homologyMap_mem` its values have the degree
`j + χ(S)`.  `so Z` orders the states of `Z`.

See more: standard textbooks
Convention: the moves of type I to IV are Khovanov's left curl, right curl, tangency and triple point: the steps `r1` (either crossing), `r2`, `r3` and inverses; `χ(S)` is births plus deaths minus saddles. -/
noncomputable def Movie.theta (R : Type) [CommRing R]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j →ₗ[R]
      khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + m.eulerChar) :=
  (Movie.homologyMap (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) so m
    i).hom.restrict (Movie.homologyMap_mem R so m i j)

end BarNatan
