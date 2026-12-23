import Canon.AlgebraicGeometry.Group.Torsor.Connection.Degree
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral

/-!
# The strata of the nilpotent cone by degree

Pairs of a principal bundle and a generic section are divided by the degree of the bundle.

## Main definitions

* `AlgebraicGeometry.StackYCStratum`: the pairs where the bundle has a given degree.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

attribute [local instance] ComplementaryLemmas.ConstantGroup.grpObjSpec Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {k H : Type u} [Field k] (q : X ⟶ Spec (CommRingCat.of k)) [CommRing H]
  [HopfAlgebra k H]

/-- The degree stratum `Y_C^u ⊆ Y_C`, for the constant group `X × P` of an affine group `P = Spec H`
and a functional `u` on the characters of `P`: the pairs `(F, η)` with `deg F = u` on every fibre
`X_t`.
See more: beilinson-drinfeld-hitchin, p. 51, prose.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
abbrev StackYCStratum (𝒱 : Over X)
    [ModObj (Over.mk (pullback.snd (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k)) q)) 𝒱]
    (gen : Set 𝒱.left) (u : Additive (GroupLike k H) →+ ℤ) :=
  ObjectProperty.FullSubcategory fun a : StackYC q _ 𝒱 gen => a.obj.toBun.HasDegree u

end AlgebraicGeometry
