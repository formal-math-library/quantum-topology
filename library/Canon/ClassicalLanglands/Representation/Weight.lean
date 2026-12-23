/-
Weight spaces of representations of affine group schemes and their differentials.
-/
import Canon.Comodule.Basic
import Canon.Lemmas.AffineGroup.InfinitesimalAction
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Weight spaces and differentials of representations

A representation of the affine group scheme with coordinate ring `A` is a comodule over `A`.
A bialgebra map `A → k[X]` to the group algebra of an abelian group `X` is a homomorphism from
the diagonalisable group with character group `X`, for instance a torus; the weight space of a
character `χ` is where this group acts through `χ`. The differential of a representation is the
action of the point derivations at the unit.

## Main definitions

* `FDComod.weightSpace`: the weight space of a character.
* `HopfAlgebra.PointDerivation.differential`: the differential of a representation.
-/

open scoped TensorProduct

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {X : Type w}
  [AddCommMonoid X]

/-- For a homomorphism `φ : A → k[X]` of bialgebras, that is a map to `Spec A` from the
diagonalisable monoid `D(X)` with character monoid `X`, the `χ`-weight space of a
representation `M` of `Spec A`: the vectors `v` on which `D(X)` acts through the character `χ`,
that is `(id ⊗ φ) (coact v) = v ⊗ χ`. For a torus `T` in a group `G` and `X` its character
lattice this is the weight space of `χ` in a representation of `G` restricted to `T`.

See more: standard textbooks
Convention: characters are written additively, and `X` may be any additive commutative monoid, the source's case being the character lattice of a torus. -/
def weightSpace (φ : A →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k A) (χ : X) : Submodule k M :=
  LinearMap.eqLocus (φ.toCoalgHom.toLinearMap.lTensor M ∘ₗ M.coact)
    ((TensorProduct.mk k M (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single χ 1))

/-- A vector has weight `χ` exactly when the group `D(X)` acts on it through `χ`. -/
theorem mem_weightSpace {φ : A →ₐc[k] AddMonoidAlgebra k X} {M : FDComod k A} {χ : X} {v : M} :
    v ∈ weightSpace φ M χ ↔
      φ.toCoalgHom.toLinearMap.lTensor M (M.coact v) =
        v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 :=
  Iff.rfl

end FDComod

attribute [local instance] LieRing.ofAssociativeRing

namespace HopfAlgebra.PointDerivation

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- A point derivation with its bracket, as an element of the Lie algebra of linear forms under
convolution. -/
def toLieAlgebra : PointDerivation k A →ₗ⁅k⁆ AffineGroup.lieAlgebra k A where
  toFun ξ := ⟨WithConv.toConv (toForm k A ξ), toForm_mul ξ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun a => toForm_lie _ _ a))

/-- The differential of a representation `M` of the affine group scheme `G = Spec A`: the
representation of the Lie algebra of `G` on the space of `M` in which the point derivation `ξ`
sends `v` to `(id ⊗ ξ) (coact v)`, the derivative at the unit of `g ↦ g v`.

See more: standard textbooks -/
def differential (M : FDComod k A) : PointDerivation k A →ₗ⁅k⁆ Module.End k M :=
  (AffineGroup.infinitesimalAction M).comp toLieAlgebra

/-- The differential is the action through the coaction. -/
theorem differential_apply (M : FDComod k A) (ξ : PointDerivation k A) (v : M) :
    differential M ξ v = TensorProduct.rid k M ((toForm k A ξ).lTensor M (M.coact v)) :=
  rfl

end HopfAlgebra.PointDerivation
