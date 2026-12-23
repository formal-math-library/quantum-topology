/-
Surfaces with the opposite orientation and the gluing of two surfaces along a part of their
boundaries.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CollarReparam
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Opposite surfaces and gluing along a part of the boundary

A bordism from the empty manifold to `N` is a compact oriented manifold with a collar
identifying its boundary with `N`.  This file has the operations on these that the vector form
of the axioms of a topological quantum field theory needs.

## Main definitions

* `BordismB.opposite S`, `BordismB.Hom.opposite s`: the bordism `S` from the empty manifold to
  `N` with the opposite orientation, a bordism from the empty manifold to `N.reverse`, and the
  same for classes.
* `BordismB.Hom.glueAlong s₁ s₂`: the class obtained from two classes with boundaries `M₁ ⊔ M₃`
  and `M₂ ⊔ M̄₃` by gluing along `M₃`, with boundary `M₁ ⊔ M₂`.
* `BordismB.tensorContract b`: the contraction of the second and fourth factors of a fourfold
  tensor product with a bilinear form `b`.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The bordism `S` from the empty manifold to `N` with the opposite orientation: the same
manifold with the opposite orientation and the same collar of its boundary, which is now a collar
of `N` with the opposite orientation.  It is a bordism from the empty manifold to `N.reverse`. -/
def opposite (S : BordismB (empty m) N) : BordismB (empty m) N.reverse where
  carrier := S.carrier
  orientation := -S.orientation
  inCollar := S.inCollar
  outCollar := S.outCollar
  isLocalDiffeomorph_inCollar := S.isLocalDiffeomorph_inCollar
  injective_inCollar := S.injective_inCollar
  preserves_inCollar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_outCollar := S.isLocalDiffeomorph_outCollar
  injective_outCollar := S.injective_outCollar
  reverses_outCollar := Manifold.Orientation.reverses_neg_iff.2 S.preserves_outCollar_neg
  disjoint_range := S.disjoint_range
  boundary_eq := S.boundary_eq

/-- Equivalent bordisms have equivalent opposites: the same diffeomorphism serves. -/
theorem Equiv.opposite {S S' : BordismB (empty m) N} (h : S.Equiv S') :
    S.opposite.Equiv S'.opposite := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := h
  exact ⟨ψ, Manifold.Orientation.neg_preserves_iff.2
    (Manifold.Orientation.reverses_neg_iff.2 hψ), h₁, h₂⟩

/-- The class of bordisms `s` from the empty manifold to `N` with the opposite orientation: the
class of the opposite of any representative, a class of bordisms from the empty manifold to
`N.reverse`. -/
def Hom.opposite (s : Hom (empty m) N) : Hom (empty m) N.reverse :=
  Quotient.map BordismB.opposite (fun _ _ h => Equiv.opposite h) s

/-- A diffeomorphism that preserves the orientations of `M` and `N` preserves the opposite
orientations. -/
theorem ClosedOrientedManifold.preserves_reverse {f : M.carrier → N.carrier}
    (hf : M.orientation.Preserves N.orientation f) :
    M.reverse.orientation.Preserves N.reverse.orientation f :=
  Manifold.Orientation.neg_preserves_iff.2 (Manifold.Orientation.reverses_neg_iff.2 hf)

/-- The identity map of `M` preserves orientation from `M` to `M` reversed twice. -/
theorem ClosedOrientedManifold.preserves_refl_reverse_reverse (M : ClosedOrientedManifold m) :
    M.orientation.Preserves M.reverse.reverse.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞) := by
  change M.orientation.Preserves (- -M.orientation) _
  rw [Manifold.Orientation.neg_neg]
  exact preserves_refl M

/-- The identity map of `M ⊔ N` preserves orientation from the disjoint union of the reverses to
the reverse of the disjoint union. -/
theorem ClosedOrientedManifold.preserves_refl_reverse_sum (M N : ClosedOrientedManifold m) :
    (M.reverse.sum N.reverse).orientation.Preserves (M.sum N).reverse.orientation
      (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ N.carrier) ∞) := by
  change ((-M.orientation).sum (-N.orientation)).Preserves (-(M.orientation.sum N.orientation)) _
  rw [Manifold.Orientation.neg_sum]
  exact preserves_refl (M.reverse.sum N.reverse)

/-- The gluing of two classes of surfaces along a common part of their boundaries.  Let `s₁` be
a class of bordisms from the empty manifold to `M₁ ⊔ M₃` and `s₂` one from the empty manifold to
`M₂ ⊔ M̄₃`.  Their disjoint union has boundary `(M₁ ⊔ M₃) ⊔ (M₂ ⊔ M̄₃)`; the symmetry brings `M̄₃`
next to `M₃`, and the cylinder over `M₃` with both ends incoming, a bordism from `M̄₃ ⊔ M₃` to the
empty manifold, is composed with these two parts of the boundary.  The result is a class of
bordisms from the empty manifold to `M₁ ⊔ M₂`: the two surfaces joined along `M₃`. -/
def Hom.glueAlong {M₁ M₂ M₃ : ClosedOrientedManifold m} (s₁ : Hom (empty m) (M₁.sum M₃))
    (s₂ : Hom (empty m) (M₂.sum M₃.reverse)) : Hom (empty m) (M₁.sum M₂) :=
  CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold m))).inv <|
    CategoryStruct.comp ((s₁ : 𝟙_ (ClosedOrientedManifold m) ⟶ M₁ ⊗ M₃) ⊗ₘ
      (s₂ : 𝟙_ (ClosedOrientedManifold m) ⟶ M₂ ⊗ M₃.reverse)) <|
    CategoryStruct.comp (α_ M₁ M₃ (M₂ ⊗ M₃.reverse)).hom <|
    M₁ ◁ (CategoryStruct.comp (β_ M₃ (M₂ ⊗ M₃.reverse)).hom <|
      CategoryStruct.comp (α_ M₂ M₃.reverse M₃).hom <|
      CategoryStruct.comp
        (M₂ ◁ (Hom.mk (cylinder M₃).bendOut : M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m)))
        (ρ_ M₂).hom)

/-- The contraction of a fourfold tensor product with a bilinear form `b` on its second and
fourth factors: the linear map from `(A ⊗ C) ⊗ (B ⊗ D)` to `A ⊗ B` that sends
`(x ⊗ z) ⊗ (y ⊗ w)` to `b z w • (x ⊗ y)`. -/
def tensorContract {A B C D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] (b : C →ₗ[ℂ] D →ₗ[ℂ] ℂ) :
    (A ⊗[ℂ] C) ⊗[ℂ] (B ⊗[ℂ] D) →ₗ[ℂ] A ⊗[ℂ] B :=
  (TensorProduct.rid ℂ (A ⊗[ℂ] B)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.lift b) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ A C B D).toLinearMap

end BordismB
