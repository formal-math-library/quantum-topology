import Canon.AlgebraicGeometry.Stack.BunG.ConstantGroup
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix

/-!
# The degree of a principal bundle on a curve

Let `P` be an affine group over a field `k` and `F` a `P`-bundle on a curve. A character `φ` of `P`
pushes `F` forward to a line bundle `φ_* F`. The degree of `F` is the functional on the characters
that takes `φ` to the degree of `φ_* F`.

## Main definitions

* `AlgebraicGeometry.Bun.HasDegree F u`: the degree of the family of bundles `F` is `u`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The affine group `Spec H` over `k` of a Hopf algebra `H`, as a group over `Spec k`. -/
abbrev _root_.ComplementaryLemmas.ConstantGroup.grpObjSpec (k H : Type u) [CommRing k] [CommRing H]
    [HopfAlgebra k H] : GrpObj (Over.mk (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))) :=
  inferInstanceAs (GrpObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

attribute [local instance] ComplementaryLemmas.ConstantGroup.grpObjSpec

variable {X : Scheme.{u}} {k H : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)} [CommRing H]
  [HopfAlgebra k H]

/-- The *degree* of the family `F` of bundles on `X`, under the affine group `P = Spec H` over the
field `k`, is the functional `u` on the characters of `P`: for each character `φ : P → 𝔾_m`, the
line bundle `φ_* F` has degree `u φ` on each fibre `X_t`. The characters are the group-like
functions on `P`, and `φ_* F` is the line bundle associated with `F` and the representation of `P`
on a line through `φ`. Only line bundles on integral locally Noetherian schemes are given a degree;
the base changes of a smooth projective curve over an algebraically closed field are such.
See more: beilinson-drinfeld-hitchin, p. 51, prose.
Catalogue: rt-def-degree-functional-p-bundle. -/
def Bun.HasDegree (F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k)))
    (u : Additive (GroupLike k H) →+ ℤ) : Prop :=
  ∀ φ : GroupLike k H, HasFibreDegree
    (((ComplementaryLemmas.ConstantGroup.toBun q _).obj F).torsor.associatedBundle (H := H)
      (FDComod.characterObj φ.val φ.isGroupLikeElem_val)) (u (.ofMul φ))

end AlgebraicGeometry
