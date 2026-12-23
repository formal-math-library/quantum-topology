/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Monoidal

/-!
# Tensor products with a complex in degree zero

A complex tensored with a complex that has terms in degree zero only is tensored term by term.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] (V X : CochainComplex (ModuleCat.{u} k) ℤ)

/-- A complex tensored term by term with the term in degree zero of another one. -/
def termwiseTensor : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((tensorRight (X.X 0)).mapHomologicalComplex _).obj V

variable {X} (hX : ∀ j, j ≠ 0 → IsZero (X.X j))

include hX in
theorem isZero_tensor (A : ModuleCat.{u} k) {j : ℤ} (hj : j ≠ 0) : IsZero (A ⊗ X.X j) :=
  (tensorLeft A).map_isZero (hX j hj)

/-- The summand of the tensor product that is the only one. -/
def termwiseTensorXIso (n : ℤ) : V.X n ⊗ X.X 0 ≅ (HomologicalComplex.tensorObj V X).X n where
  hom := ιTensorObj V X n 0 n (add_zero n)
  inv := mapBifunctorDesc fun i₁ i₂ h =>
    if hi : i₂ = 0 then
      ((V.XIsoOfEq (by simpa [hi] using h)).hom ⊗ₘ (X.XIsoOfEq hi).hom)
    else 0
  hom_inv_id := by
    rw [ι_mapBifunctorDesc, dif_pos rfl]
    simp
  inv_hom_id := mapBifunctor.hom_ext fun i₁ i₂ h => by
    by_cases hi : i₂ = 0
    · subst hi
      obtain rfl : i₁ = n := by simpa using h
      rw [ι_mapBifunctorDesc_assoc, dif_pos rfl]
      simp
    · exact (isZero_tensor hX _ hi).eq_of_src _ _

/-- The tensor product with a complex in degree zero is formed term by term. -/
def termwiseTensorIso : termwiseTensor V X ≅ HomologicalComplex.tensorObj V X :=
  Hom.isoOfComponents (termwiseTensorXIso V hX) fun i j hij => by
    have h : mapBifunctor.d₂ V X (curriedTensor _) (ComplexShape.up ℤ) i 0 j = 0 := by
      rw [mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
        (hX 1 one_ne_zero).eq_of_tgt (X.d 0 1) 0, Functor.map_zero, zero_comp, smul_zero]
    change ιTensorObj V X i 0 i _ ≫ _ = (V.d i j ▷ X.X 0) ≫ ιTensorObj V X j 0 j _
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, h, add_zero,
      mapBifunctor.d₁_eq _ _ _ _ hij _ _ (add_zero j)]
    exact one_smul _ _

end ComplementaryLemmas
