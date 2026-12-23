/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SingularCohomology.One
import Canon.FurtherNotions.BorelFrames
import Canon.Topology.GSpace.UniversalFree

/-!
# The class of a twisting in equivariant cohomology

A twisting of the equivariant `K`-theory of a space `X`, an equivariant bundle of algebras of
compact operators, has a class in `H³_G(X; ℤ) = H³(EG ×_G X; ℤ)`: the obstruction to a lift of its
bundle of frames, a bundle for the projective unitary group `PU(H)`, to the unitary group `U(H)`.

## Main definitions

* `Supplements.IsLiftingClass`: the obstruction class of a bundle of frames.
* `Supplements.HasTwistingClass`: the class of a twisting.
-/

noncomputable section

open AlgebraicTopology CategoryTheory KTheory TopGSpace

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `q : Q → Y` be a bundle of frames, on whose fibres the unitary operators of `H` act by `a`,
simply transitively up to scalars.  The class `c` of the base is the **obstruction to a lift** of
the bundle from `PU(H)` to `U(H)`, the transgression of the first Chern class of the circle bundle
`U(H) → PU(H)`.  That is, some cocycle `ω` of `c` pulls back to the coboundary of a cochain `β` of
`Q`, and `β` changes along the fibres by that Chern class: on `Q × U(H)` the difference of its
pull-backs along the action and along the projection is the coboundary of a cochain `α` with the
value `1` on each loop `t ↦ (x, exp (2 π i t))`. -/
def IsLiftingClass {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y] (q : C(Q, Y))
    (a : C(Q × StrongUnitary H, Q)) (c : singularCohomologyB ℤ Y ℤ 3) : Prop :=
  ∃ (ω : singularCocyclesB ℤ Y ℤ 3) (β : singularCochain Q ℤ 2)
    (α : singularCochain (Q × StrongUnitary H) ℤ 1),
    Submodule.Quotient.mk ω = c ∧
    singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω ∧
    singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β ∧
    ∀ x : Q, α (SingularSimplex.ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 1

variable {G X P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (EG : TopGSpace G)

/-- The class `c` in `H³_G(X; ℤ) = H³(EG ×_G X; ℤ)` is the **class of the twisting** `τ`, an
equivariant bundle over `X` of algebras of compact operators: its Dixmier–Douady class, the
obstruction to a lift of the bundle `EG ×_G P` of its frames from the projective unitary group to
the unitary group.  It is the image of this bundle under the connecting maps
`H¹(PGL(H)) → H²(GL(1)) → H³(ℤ)` (`Supplements.hasTwistingClass_iff_expConnecting`), for
`H = ℂⁿ` the class `ProjectiveBundleCocycle.ddClass`
(`Supplements.hasTwistingClass_iff_ddClass`).  For compact Hausdorff `G` and `X` the space
`EG ×_G X` is paracompact and Hausdorff, as these theorems ask
(`TopGSpace.IsFreeCellComplex.paracompactSpace_borelConstruction` and
`TopGSpace.IsFreeCellComplex.t2Space_borelConstruction`).

See more: teleman-five-lectures-tft p.10
Convention: a relation, as it is a theorem that each twisting has exactly one class; the obstruction is read in singular cohomology, as the transgression of the Chern class of `U(H) → PU(H)`; `EG` is any model; the class is positive when a scalar loop counts `1`. -/
structure HasTwistingClass [IsTopologicalGroup G]
    (c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3) :
    Prop where
  /-- The space `EG` is a universal free `G`-space. -/
  isUniversalFree : IsUniversalFree G EG
  /-- The class is the obstruction to the lift. -/
  isLiftingClass : IsLiftingClass (borelProjection τ EG) (borelAct τ EG) c

end Supplements
