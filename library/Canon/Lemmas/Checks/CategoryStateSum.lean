/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TracePairing
import Canon.StateSum.Spherical
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The state sum model of a non-degenerate spherical category

Barrett and Westbury (Definition 2.8 and Section 3 of their paper) use the trace pairing of a
non-degenerate spherical category to turn a linear form on morphisms into a morphism.

* `sphericalTrace_eq_iff`: the trace `StateSum.sphericalTrace` of an endomorphism is the scalar of
  its left and of its right trace.
* `isNonDegenerate_iff_bijective`: a category is non-degenerate exactly when the trace pairing
  identifies the morphisms from `X` to `Y` with the linear forms on the morphisms from `Y` to `X`.
* `categoryModel_pos_eq_iff`, `categoryModel_neg_eq_iff`: the partition functions of the state sum
  model `StateSum.categoryModel` of a non-degenerate category are the only linear maps whose
  pairings with morphisms are the traces that the source assigns to the two tetrahedra.
-/

universe w v u

namespace Checks.CategoryStateSum

open CategoryTheory MonoidalCategory StateSum
open scoped TensorProduct

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The left trace of an endomorphism is the multiple of the identity of the unit object by its
trace. -/
theorem leftTrace_eq {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = sphericalTrace k X f • 𝟙 (𝟙_ C) :=
  ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).apply_symm_apply
      (PivotalCategoryB.leftTrace f)).symm

/-- **The trace is the scalar of both traces.**  A scalar is the trace of an endomorphism exactly
when the left trace and the right trace of the endomorphism both are its multiple of the identity
of the unit object. -/
theorem sphericalTrace_eq_iff {X : C} (f : X ⟶ X) (c : k) :
    sphericalTrace k X f = c ↔ PivotalCategoryB.leftTrace f = c • 𝟙 (𝟙_ C) ∧
      PivotalCategoryB.rightTrace f = c • 𝟙 (𝟙_ C) := by
  rw [← IsSpherical.leftTrace_eq_rightTrace, and_self, leftTrace_eq k]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  refine (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h

variable (C) in
/-- **Definition 2.8 of the source.**  An additive spherical category is non-degenerate exactly
when for all objects `X` and `Y` the trace pairing is an isomorphism from the space of morphisms
`X ⟶ Y` onto the dual of the space of morphisms `Y ⟶ X`. -/
theorem isNonDegenerate_iff_bijective :
    IsNonDegenerate C ↔ ∀ X Y : C, Function.Bijective fun f : X ⟶ Y =>
      (sphericalTrace k X ∘ₗ Linear.leftComp k X f : (Y ⟶ X) →ₗ[k] k) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  constructor
  · intro h X Y
    have hl : Function.Injective (tracePairing (sphericalTrace k) X Y) := by
      refine (injective_iff_map_eq_zero _).2 fun f hf => (h X Y).1 f fun g => ?_
      exact (sphericalTrace_eq_zero_iff k (f ≫ g)).1 (LinearMap.congr_fun hf g)
    have hr : Function.Injective (tracePairing (sphericalTrace k) X Y).flip := by
      refine (injective_iff_map_eq_zero _).2 fun g hg => (h X Y).2 g fun f => ?_
      exact (sphericalTrace_eq_zero_iff k (f ≫ g)).1 (LinearMap.congr_fun hg f)
    exact (LinearMap.IsPerfPair.of_injective hl hr).bijective_left
  · intro h
    have key : ∀ (X Y : C) (f : X ⟶ Y),
        (∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) → f = 0 := by
      intro X Y f hf
      refine (h X Y).1 (LinearMap.ext fun g => ?_)
      have h0 : sphericalTrace k X (f ≫ g) = 0 := (sphericalTrace_eq_zero_iff k (f ≫ g)).2 (hf g)
      simpa using h0
    refine fun X Y => ⟨key X Y, fun g hg => key Y X g fun f => ?_⟩
    rw [PivotalCategoryB.leftTrace_comp_comm]
    exact hg f

/-- In a non-degenerate category a linear map `A` into a tensor product of two spaces of morphisms
is the map that the trace pairings make of a family `φ` of linear forms exactly when its pairings
with morphisms in the opposite directions are the values of `φ`. -/
theorem eq_inverseOrZero_comp_iff (hC : IsNonDegenerate C) {W W' : Type*} [AddCommGroup W]
    [Module k W] [AddCommGroup W'] [Module k W'] {X Y X' Y' : C}
    (φ : W ⊗[k] W' →ₗ[k] Module.Dual k ((Y ⟶ X) ⊗[k] (Y' ⟶ X')))
    (A : W ⊗[k] W' →ₗ[k] (X ⟶ Y) ⊗[k] (X' ⟶ Y')) :
    A = inverseOrZero (tracePairing₂ (sphericalTrace k) X Y X' Y') ∘ₗ φ ↔
      ∀ (w : W) (w' : W') (x : Y ⟶ X) (x' : Y' ⟶ X'),
        TensorProduct.dualDistrib k _ _ ((sphericalTrace k X ∘ₗ Linear.rightComp k X x) ⊗ₜ[k]
          (sphericalTrace k X' ∘ₗ Linear.rightComp k X' x')) (A (w ⊗ₜ[k] w')) =
            φ (w ⊗ₜ[k] w') (x ⊗ₜ[k] x') := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  have hb : Function.Bijective (tracePairing₂ (sphericalTrace k) X Y X' Y') :=
    dualDistrib_map_bijective _ _ ((isNonDegenerate_iff_bijective k C).1 hC X Y)
      ((isNonDegenerate_iff_bijective k C).1 hC X' Y')
  have hpair : ∀ (t : (X ⟶ Y) ⊗[k] (X' ⟶ Y')) (x : Y ⟶ X) (x' : Y' ⟶ X'),
      tracePairing₂ (sphericalTrace k) X Y X' Y' t (x ⊗ₜ[k] x') =
        TensorProduct.dualDistrib k _ _ ((sphericalTrace k X ∘ₗ Linear.rightComp k X x) ⊗ₜ[k]
          (sphericalTrace k X' ∘ₗ Linear.rightComp k X' x')) t := by
    intro t x x'
    induction t with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]
    | tmul a b => simp [tracePairing₂, tracePairing]
  rw [inverseOrZero, dif_pos hb]
  constructor
  · rintro rfl w w' x x'
    rw [← hpair]
    exact LinearMap.congr_fun ((LinearEquiv.ofBijective _ hb).apply_symm_apply (φ (w ⊗ₜ[k] w'))) _
  · intro h
    refine TensorProduct.ext' fun w w' => (LinearEquiv.ofBijective _ hb).injective ?_
    refine Eq.trans ?_ ((LinearEquiv.ofBijective _ hb).apply_symm_apply (φ (w ⊗ₜ[k] w'))).symm
    exact TensorProduct.ext' fun x x' => (hpair _ x x').trans (h w w' x x')

/-- **The positive tetrahedron.**  In a non-degenerate category the partition function of the
positively oriented tetrahedron with labels `a, b, c, d, e, f` is the only linear map `A` for
which the pairing of `A (β ⊗ δ)` with `α` and `γ` is the trace of `β (1 ⊗ δ) (α ⊗ 1) γ`, composed
from the left to the right. -/
theorem categoryModel_pos_eq_iff (hC : IsNonDegenerate C)
    (a b c d e f : {X : C // IsSimpleObject k X})
    (A : (f.1 ⟶ d.1 ⊗ b.1) ⊗[k] (b.1 ⟶ c.1 ⊗ a.1) →ₗ[k]
      (e.1 ⟶ d.1 ⊗ c.1) ⊗[k] (f.1 ⟶ e.1 ⊗ a.1)) :
    A = (categoryModel k C).pos a b c d e f ↔
      ∀ (β : f.1 ⟶ d.1 ⊗ b.1) (δ : b.1 ⟶ c.1 ⊗ a.1) (α : d.1 ⊗ c.1 ⟶ e.1) (γ : e.1 ⊗ a.1 ⟶ f.1),
        TensorProduct.dualDistrib k _ _ ((sphericalTrace k e.1 ∘ₗ Linear.rightComp k e.1 α) ⊗ₜ[k]
          (sphericalTrace k f.1 ∘ₗ Linear.rightComp k f.1 γ)) (A (β ⊗ₜ[k] δ)) =
            sphericalTrace k f.1 (β ≫ d.1 ◁ δ ≫ (α_ d.1 c.1 a.1).inv ≫ α ▷ a.1 ≫ γ) :=
  eq_inverseOrZero_comp_iff k hC
    (posForm (sphericalTrace k) (a : C) (b : C) (c : C) (d : C) (e : C) (f : C)) A

/-- **The negative tetrahedron.**  In a non-degenerate category the partition function of the
negatively oriented tetrahedron with labels `a, b, c, d, e, f` is the only linear map `A` for
which the pairing of `A (α ⊗ γ)` with `β` and `δ` is the trace of `γ (α ⊗ 1) (1 ⊗ δ) β`, composed
from the left to the right. -/
theorem categoryModel_neg_eq_iff (hC : IsNonDegenerate C)
    (a b c d e f : {X : C // IsSimpleObject k X})
    (A : (e.1 ⟶ d.1 ⊗ c.1) ⊗[k] (f.1 ⟶ e.1 ⊗ a.1) →ₗ[k]
      (f.1 ⟶ d.1 ⊗ b.1) ⊗[k] (b.1 ⟶ c.1 ⊗ a.1)) :
    A = (categoryModel k C).neg a b c d e f ↔
      ∀ (α : e.1 ⟶ d.1 ⊗ c.1) (γ : f.1 ⟶ e.1 ⊗ a.1) (β : d.1 ⊗ b.1 ⟶ f.1) (δ : c.1 ⊗ a.1 ⟶ b.1),
        TensorProduct.dualDistrib k _ _ ((sphericalTrace k f.1 ∘ₗ Linear.rightComp k f.1 β) ⊗ₜ[k]
          (sphericalTrace k b.1 ∘ₗ Linear.rightComp k b.1 δ)) (A (α ⊗ₜ[k] γ)) =
            sphericalTrace k f.1 (γ ≫ α ▷ a.1 ≫ (α_ d.1 c.1 a.1).hom ≫ d.1 ◁ δ ≫ β) :=
  eq_inverseOrZero_comp_iff k hC
    (negForm (sphericalTrace k) (a : C) (b : C) (c : C) (d : C) (e : C) (f : C)) A

end Checks.CategoryStateSum
