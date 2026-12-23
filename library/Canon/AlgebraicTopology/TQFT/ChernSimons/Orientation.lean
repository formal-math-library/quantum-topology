/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.BordismFamily
import Canon.KTheory.CliffordTwisting

/-!
# The `K`-theory twisting of a family of surfaces

For a family `X → S` of bordisms between bundles of oriented 1-manifolds, the push-pull
construction of Freed, Hopkins and Teleman needs a twist of `K`-theory which comes from the
parameter space: the real cohomology of the fibres is a flat virtual bundle
`H•(X/S) = H^even - H^odd`, and `τ_{X/S}` is its Clifford twisting.

## Main definitions

* `BordismB.BordismFamily.CohomologyMetric`: a Euclidean structure on the bundle `H•(X/S)`.
* `BordismB.BordismFamily.kTwisting`: the twisting `τ_{X/S}`.
-/

noncomputable section

namespace BordismB.BordismFamily

variable {S : Type} [TopologicalSpace S]

/-- A Euclidean structure on `H•(X/S)`, for a family of surfaces whose fibrewise cohomology forms
a flat bundle: orthogonal atlases on the even and on the odd cohomology of the fibres which give
the same vector bundles as the flat atlases.

See more: standard textbooks
Convention: a Euclidean structure is given as a reduction of the structure group to the orthogonal group. -/
structure CohomologyMetric (F : BordismFamily S 1) (h : F.IsCohomologyFlat) where
  /-- Orthonormal frames of the even cohomology. -/
  even : KTheory.LinearAtlas F.evenCohomology
  /-- Orthonormal frames of the odd cohomology. -/
  odd : KTheory.LinearAtlas F.oddCohomology
  isOrthogonal_even : even.IsOrthogonal
  isOrthogonal_odd : odd.IsOrthogonal
  isCompatible_even : even.IsCompatible (evenAtlas h)
  isCompatible_odd : odd.IsCompatible (oddAtlas h)

/-- The **twisting `τ_{X/S}`** of complex `K`-theory of a family `X → S` of bordisms between
bundles of oriented 1-manifolds whose fibrewise real cohomology forms a flat bundle: the Clifford
twisting of that bundle, as the virtual bundle `H•(X/S) = (H⁰ ⊕ H²) - H¹`.  Over `s` it is the
complexified Clifford algebra of the real cohomology of the fibre `X_s`, in which the even
classes square to their squared length and the odd ones to its negative.  It can be non-trivial
when the cohomology has monodromy, as for two discs exchanged around a loop.

See more: fht-consistent-orientation-moduli p.20
See more: fht-consistent-orientation-moduli p.21
Convention: the class of `H•` in `KO` is `H^even - H^odd`, and cohomology of a surface vanishes above degree 2; a Euclidean structure on the bundle is an argument, and two of them give isomorphic twistings (`kTwisting_iso`). -/
def kTwisting (F : BordismFamily S 1) {h : F.IsCohomologyFlat} (g : F.CohomologyMetric h) :
    KTheory.GradedAlgebraBundle S :=
  g.even.cliffordTwisting (B := g.odd) g.isOrthogonal_even g.isOrthogonal_odd

end BordismB.BordismFamily

end
