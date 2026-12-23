/-
The Khovanov spectrum of an oriented link diagram.
-/
import Canon.Burnside.Realization
import Canon.Khovanov.BurnsideFunctor

/-!
# The Khovanov spectrum

Lipshitz and Sarkar refine the Khovanov homology of a link to a family of spectra, one for
every quantum grading. In the model of Lawson, Lipshitz and Sarkar the spectrum of an oriented
diagram with `n` crossings, `n₋` of them negative, is built from the Khovanov functor on the
cube `2^n` with values in the Burnside category: a spatial refinement of the functor by little
boxes is realised as a homotopy colimit over `2^n_+`, and the realisation is desuspended `n₋`
times.

The functor, the dimension of the refinement and its little boxes are choices, so the
construction gives many spectra. They are kept as a predicate.

* `KhovanovB.IsSpectrum D o J X`: the formal suspension `X` is a Khovanov spectrum of the
  oriented diagram `(D, o)` for the set `J` of quantum gradings: for the set of all integers a
  Khovanov spectrum of the diagram, and for a set with one element `j` a Khovanov spectrum in
  the quantum grading `j`.
-/

namespace KhovanovB

open CategoryTheory

/-- The formal suspension `X` of a pointed space is a **Khovanov spectrum** of the oriented
diagram `(D, o)` for the set `J` of quantum gradings. Every such `X` is stably equivalent to every
spectrum that realises the framed Khovanov flow category of `(D, o)` in these gradings
(`KhovanovB.IsSpectrum.stablyEquivalent_of_isFlowSpectrum`).

Convention: the functor, the dimension and the little boxes are chosen, so the spectra of a diagram form a class, given as a predicate; a spectrum is a pointed space with an integer, `Topology.FormalSuspension`. 

The definition asks for a Khovanov functor `F` of `(D, o)` for `J`, defined on the cube `2^n` of
the `n` crossings with values in the Burnside category, a natural number `k` and a `k`-dimensional
spatial refinement `R` of `F` such that `X` is the `n₋`-fold formal desuspension of the realisation
of `R`, where `n₋` is the number of negative crossings of `(D, o)`. The realisation of `R` is the
formal `k`-fold desuspension of the homotopy colimit of the diagram of `R`, extended to `2^n_+` by a
point.

For `J = {j}` these are the spectra `X^j_Kh` in the quantum grading `j`, built from the part
`F^j_Kh` of the Khovanov functor; for the set `J` of all integers they are the spectra `X_Kh`
of the whole functor.

Every oriented diagram has such a spectrum (`KhovanovB.exists_isSpectrum`), any two for the same `J`
are stably homotopy equivalent (`KhovanovB.IsSpectrum.stablyEquivalent`), and for `J = {j}` its
reduced cohomology is the Khovanov homology in the quantum grading `j`
(`KhovanovB.IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology`).

See more: standard textbooks
See more: lawson-lipshitz-sarkar-burnside p.57 -/
def IsSpectrum (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) : Prop :=
  ∃ F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0},
    IsBurnsideFunctor D o J F ∧ ∃ (k : ℕ) (R : Burnside.SpatialRefinement F k),
      X = R.realization.suspend
        (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))

end KhovanovB
