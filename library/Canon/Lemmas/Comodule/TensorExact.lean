/-
The tensor product of finite-dimensional comodules over a bialgebra is exact in each variable.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Exactness of the tensor product of comodules

Let `A` be a bialgebra over a field `k`. Tensoring with a finite-dimensional comodule `U`, on
either side, carries short exact sequences of comodules to short exact sequences, because the
underlying sequences of vector spaces stay exact. So the functors `U ⊗ -` and `- ⊗ U` on the
category of finite-dimensional comodules preserve finite limits and finite colimits.

* `FDComod.toLinearMap_whiskerLeft`, `FDComod.toLinearMap_whiskerRight`: the linear maps
  under `U ◁ f` and `f ▷ U`.
* `FDComod.shortExact_map_tensorLeft`, `FDComod.shortExact_map_tensorRight`.
* The instances `PreservesFiniteLimits` and `PreservesFiniteColimits` for `tensorLeft U` and
  `tensorRight U`.
-/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The linear map under `U ◁ f` is the identity of `U` tensored with `f`. -/
theorem toLinearMap_whiskerLeft (U : FDComod k A) {M N : FDComod k A} (f : M ⟶ N) :
    Hom.toLinearMap (U ◁ f) = (Hom.toLinearMap f).lTensor U := rfl

/-- The linear map under `f ▷ U` is `f` tensored with the identity of `U`. -/
theorem toLinearMap_whiskerRight {M N : FDComod k A} (f : M ⟶ N) (U : FDComod k A) :
    Hom.toLinearMap (f ▷ U) = (Hom.toLinearMap f).rTensor U := rfl

/-- Tensoring on the left with a comodule carries short exact sequences of comodules to short
exact sequences. -/
theorem shortExact_map_tensorLeft (U : FDComod k A) {S : ShortComplex (FDComod k A)}
    (hS : S.ShortExact) : (S.map (tensorLeft U)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hex : Function.Exact (Hom.toLinearMap S.f) (Hom.toLinearMap S.g) :=
    (LinearMap.exact_iff).2 (range_eq_ker_of_shortExact hS).symm
  refine shortExact_of_range_eq_ker (U ◁ S.f) (U ◁ S.g) (S.map (tensorLeft U)).zero ?_ ?_ ?_
  · rw [toLinearMap_whiskerLeft]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (injective_of_mono S.f)
  · rw [toLinearMap_whiskerLeft]
    exact LinearMap.lTensor_surjective _ (surjective_of_epi S.g)
  · rw [toLinearMap_whiskerLeft, toLinearMap_whiskerLeft]
    exact ((LinearMap.exact_iff).1 (lTensor_exact U hex (surjective_of_epi S.g))).symm

/-- Tensoring on the right with a comodule carries short exact sequences of comodules to short
exact sequences. -/
theorem shortExact_map_tensorRight (U : FDComod k A) {S : ShortComplex (FDComod k A)}
    (hS : S.ShortExact) : (S.map (tensorRight U)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hex : Function.Exact (Hom.toLinearMap S.f) (Hom.toLinearMap S.g) :=
    (LinearMap.exact_iff).2 (range_eq_ker_of_shortExact hS).symm
  refine shortExact_of_range_eq_ker (S.f ▷ U) (S.g ▷ U) (S.map (tensorRight U)).zero ?_ ?_ ?_
  · rw [toLinearMap_whiskerRight]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ (injective_of_mono S.f)
  · rw [toLinearMap_whiskerRight]
    exact LinearMap.rTensor_surjective _ (surjective_of_epi S.g)
  · rw [toLinearMap_whiskerRight, toLinearMap_whiskerRight]
    exact ((LinearMap.exact_iff).1 (rTensor_exact U hex (surjective_of_epi S.g))).symm

/-- Tensoring on the left with a comodule preserves finite limits and finite colimits. -/
theorem preservesFinite_tensorLeft (U : FDComod k A) :
    PreservesFiniteLimits (tensorLeft U) ∧ PreservesFiniteColimits (tensorLeft U) := by
  have h := ((tensorLeft U).exact_tfae).out 0 3
  exact h.1 fun _ hS => shortExact_map_tensorLeft U hS

/-- Tensoring on the right with a comodule preserves finite limits and finite colimits. -/
theorem preservesFinite_tensorRight (U : FDComod k A) :
    PreservesFiniteLimits (tensorRight U) ∧ PreservesFiniteColimits (tensorRight U) := by
  have h := ((tensorRight U).exact_tfae).out 0 3
  exact h.1 fun _ hS => shortExact_map_tensorRight U hS

/-- Tensoring on the left with a comodule preserves finite limits. -/
instance instPreservesFiniteLimitsTensorLeft (U : FDComod k A) :
    PreservesFiniteLimits (tensorLeft U) :=
  (preservesFinite_tensorLeft U).1

/-- Tensoring on the left with a comodule preserves finite colimits. -/
instance instPreservesFiniteColimitsTensorLeft (U : FDComod k A) :
    PreservesFiniteColimits (tensorLeft U) :=
  (preservesFinite_tensorLeft U).2

/-- Tensoring on the right with a comodule preserves finite limits. -/
instance instPreservesFiniteLimitsTensorRight (U : FDComod k A) :
    PreservesFiniteLimits (tensorRight U) :=
  (preservesFinite_tensorRight U).1

/-- Tensoring on the right with a comodule preserves finite colimits. -/
instance instPreservesFiniteColimitsTensorRight (U : FDComod k A) :
    PreservesFiniteColimits (tensorRight U) :=
  (preservesFinite_tensorRight U).2

end FDComod
