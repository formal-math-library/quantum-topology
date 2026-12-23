import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.NormalForm

noncomputable section

open Filter Set

namespace Complex

/-- A function `f : ℂ → ℂ`, given on a nonempty open set `U`, *has a meromorphic continuation to
`ℂ`* if some function `g`, meromorphic at every point of `ℂ`, agrees with `f` along a subset of
`U` whose complement in `U` is discrete in `U` (`g =ᶠ[codiscreteWithin U] f`). Openness and
nonemptiness of `U` are part of the predicate: on the empty set the continuation would not be
unique, so `HasMeromorphicContinuation f ∅` is false.
Original citation: Ahlfors, Complex Analysis.
See more: Wikipedia, Analytic continuation.
Catalogue: nt-def-analytic-continuation-of-l-function. -/
structure HasMeromorphicContinuation (f : ℂ → ℂ) (U : Set ℂ) : Prop where
  /-- The set on which `f` is given is open. -/
  isOpen : IsOpen U
  /-- The set on which `f` is given is nonempty (so that the continuation is unique). -/
  nonempty : U.Nonempty
  /-- Some function meromorphic on all of `ℂ` agrees with `f` codiscretely within `U`. -/
  exists_meromorphic : ∃ g : ℂ → ℂ, Meromorphic g ∧ g =ᶠ[codiscreteWithin U] f

/-- The meromorphic continuation to `ℂ` of a function `f` given on the nonempty open set `U`:
the Mathlib normal form on `ℂ` (`toMeromorphicNFOn · univ`) of any meromorphic function on `ℂ`
that agrees with `f` codiscretely within `U`. It is the unique function that is meromorphic in
normal form at every point of `ℂ` and agrees with `f` codiscretely within `U`, so the witness
picked by `Exists.choose` does not affect its value. Its value at a removable singularity is the
limit there; at a pole it is `0` (Mathlib's normal-form convention). Where `f` is analytic on
`U`, it equals `f` at every point of `U`.
Original citation: Ahlfors, Complex Analysis.
See more: Wikipedia, Analytic continuation.
Catalogue: nt-def-analytic-continuation-of-l-function. -/
def meromorphicContinuation (f : ℂ → ℂ) (U : Set ℂ) (h : HasMeromorphicContinuation f U) :
    ℂ → ℂ :=
  toMeromorphicNFOn h.exists_meromorphic.choose univ

end Complex

end
