/-
The Khovanov spectrum of an oriented link diagram made with the left pair.
-/
import Canon.Burnside.Realization
import Canon.Khovanov.LadybugLeft

/-!
# The Khovanov spectrum made with the left pair

The Khovanov spectrum is built with a ladybug matching, and there are two of them: that of the
right pair, used throughout, and that of the left pair. Lipshitz and Sarkar show that the
spectra made with the left pair have the stable homotopy type of the spectra made with the
right pair. This file names the spectra made with the left pair, so that this can be said.

* `KhovanovB.IsSpectrumLeft D o J X`: the formal suspension `X` is a Khovanov spectrum of the
  oriented diagram `(D, o)` made with the left pair, for the set `J` of quantum gradings: for
  the set of all integers a spectrum of the diagram, and for a set with one element `j` a
  spectrum in the quantum grading `j`.
-/

namespace KhovanovB

open CategoryTheory

/-- The formal suspension `X` of a pointed space is a **Khovanov spectrum made with the left
pair** of the oriented diagram `(D, o)`, for the set `J` of quantum gradings. This means that
there are a Khovanov functor `F` of `(D, o)` for `J` made with the left pair, defined on the
cube `2^n` of the `n` crossings with values in the Burnside category, a natural number `k` and
a `k`-dimensional spatial refinement `R` of `F` such that `X` is the `n₋`-fold formal
desuspension of the realisation of `R`, where `n₋` is the number of negative crossings of
`(D, o)`.

This is the construction of the Khovanov spectrum with the ladybug matching of the left pair in
the place of that of the right pair.

For `J = {j}` these are the spectra in the quantum grading `j`, built from the part in that
grading of the functor made with the left pair; for the set `J` of all integers they are the
spectra of the whole functor. The differential preserves the quantum grading, so the whole
functor is the disjoint union of its parts in the single gradings and a set `J` selects some of
these parts. Only the gradings in which the diagram has generators matter.

See more: lipshitz-sarkar-khovanov-homotopy-type p.55
See more: lipshitz-sarkar-khovanov-homotopy-type p.39
See more: lawson-lipshitz-sarkar-burnside p.57
Convention: as for `IsSpectrum`, J all integers gives X_Kh and J = {j} gives X^j_Kh, here with the left pair for the right; other J is the same construction on the part of the functor in those gradings; realised in the model of Lawson, Lipshitz and Sarkar; the choices make a class, given as a predicate. -/
def IsSpectrumLeft (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) : Prop :=
  ∃ F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0},
    IsBurnsideFunctorLeft D o J F ∧ ∃ (k : ℕ) (R : Burnside.SpatialRefinement F k),
      X = R.realization.suspend
        (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))

end KhovanovB
