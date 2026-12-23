/-
The splitting spaces of a fusion theory.
-/
import Canon.FusionTheory.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splitting spaces

A fusion theory attaches to three labels `a`, `b`, `c` the space of the ways in which a particle
of charge `c` splits into a particle of charge `a` followed by one of charge `b`. In
`FusionTheory` this space is given by an orthonormal basis, the finite set `V a b c`. This file
defines the Hilbert space itself.

## Main definitions

* `FusionTheory.SplittingSpace T a b c`: the splitting space `V_c^{ab}` of the fusion theory `T`.
-/

noncomputable section

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The splitting space `V_c^{ab}` of a fusion theory `T`, for labels `a`, `b`, `c`: the
finite-dimensional complex Hilbert space of the states of a particle of charge `a` followed by a
particle of charge `b` whose total charge is `c`. It is the Hilbert space with orthonormal basis
`T.V a b c`, the basic splittings of `c` into `a b` that the fusion theory records, so its
dimension is the fusion multiplicity.

See more: kitaev-anyons p.67
See more: kitaev-anyons p.68
Convention: the space is the one spanned by the orthonormal basis `T.V a b c` of the fusion theory, with coordinates in that basis; the order of the two particles along the line is the order of the first two arguments. -/
def SplittingSpace (T : FusionTheory M) (a b c : M) : Type :=
  EuclideanSpace ℂ (T.V a b c)
deriving NormedAddCommGroup, InnerProductSpace ℂ

instance SplittingSpace.instFiniteDimensional (T : FusionTheory M) (a b c : M) :
    FiniteDimensional ℂ (T.SplittingSpace a b c) := by
  change FiniteDimensional ℂ (EuclideanSpace ℂ _)
  infer_instance

end FusionTheory
