import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Mathlib.CategoryTheory.GradedObject.Bifunctor

universe u

open CategoryTheory Limits

namespace PointedSSet

/-- The category `S∗^N` of sequences of pointed simplicial sets, `N` the discrete category on the
non-negative integers (objects `0, 1, 2, …`, identity maps only): an object is a sequence of
pointed simplicial sets `Xₙ`, one for each `n ∈ ℕ`, a map `f : X → Y` a sequence of pointed maps
`fₙ : Xₙ → Yₙ` with no condition relating different levels and no equivariance condition. It is
Mathlib's category `GradedObject ℕ PointedSSet` of `ℕ`-graded objects, equivalent to the functor
category `Discrete ℕ ⥤ PointedSSet` by `piEquivalenceFunctorDiscrete`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.1.
Catalogue: ht-def-category-of-sequences. -/
abbrev Sequence : Type (u + 1) := GradedObject ℕ PointedSSet.{u}

namespace Sequence

/-- The graded smash product `X ⊗ Y` of sequences, functorial in both variables: in degree `n`
the wedge `(X ⊗ Y)ₙ = ⋁_{p+q=n} Xₚ ∧ Y_q` (the coproduct in `S∗` of the smash products
`Xₚ ∧ Y_q` over the pairs with `p + q = n`), a pair of maps `f : X → X'`, `g : Y → Y'` acting on
the summand `Xₚ ∧ Y_q` by `fₚ ∧ g_q`. It is Mathlib's `GradedObject.mapBifunctorMap` for the
curried smash product `∧ : S∗ ⥤ S∗ ⥤ S∗` and the addition `ℕ × ℕ → ℕ`; the inclusion of the
summand `Xₚ ∧ Y_q` into `(X ⊗ Y)_{p+q}` is `GradedObject.ιMapBifunctorMapObj`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.3.2.
Catalogue: ht-def-graded-smash-product-of-sequences. -/
noncomputable def gradedSmash : Sequence.{u} ⥤ Sequence.{u} ⥤ Sequence.{u} :=
  GradedObject.mapBifunctorMap (Functor.curry.obj smash) fun ij => ij.1 + ij.2

end Sequence

end PointedSSet
