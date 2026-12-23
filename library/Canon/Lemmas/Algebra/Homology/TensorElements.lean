/-
Maps out of a tensor product of cochain complexes of modules on pure tensors.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal

/-!
# Tensor products of cochain complexes on elements

Linear maps on the summands `K.X p ⊗ L.X q` give a map on the tensor product of two cochain
complexes of modules.  Its values on a pure tensor and on the differential of a pure tensor are
written out here.

## Main results

* `CochainComplex.tensorDesc_ι`: the value on a pure tensor.
* `CochainComplex.tensorDesc_d`: the value on `d (a ⊗ b) = da ⊗ b + (-1)^p a ⊗ db`.

This file contains lemmas and auxiliary definitions only.
-/

open CategoryTheory HomologicalComplex MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ} {A : ModuleCat.{u} R}
  (φ : ∀ p q : ℤ, K.X p ⊗ L.X q ⟶ A)

/-- The map on the tensor product with given values on pure tensors. -/
abbrev tensorDesc (m : ℤ) : (tensorObj K L).X m ⟶ A :=
  mapBifunctorDesc fun p q _ => φ p q

/-- The value on a pure tensor. -/
theorem tensorDesc_ι (p q m : ℤ) (h : p + q = m) (x : (K.X p ⊗ L.X q : ModuleCat R)) :
    (tensorDesc φ m).hom ((ιTensorObj K L p q m h).hom x) = (φ p q).hom x :=
  congrArg (fun ψ => ModuleCat.Hom.hom ψ x) (ι_mapBifunctorDesc (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun p q _ => φ p q) p q h)

/-- **The value on the differential of a pure tensor.** -/
theorem tensorDesc_d (p q m : ℤ) (h : p + q = m) (a : K.X p) (b : L.X q) :
    (tensorDesc φ (m + 1)).hom (((tensorObj K L).d m (m + 1)).hom
      ((ιTensorObj K L p q m h).hom (a ⊗ₜ[R] b))) =
      (φ (p + 1) q).hom ((K.d p (p + 1)).hom a ⊗ₜ[R] b) +
        ((p.negOnePow : ℤˣ) : ℤ) • (φ p (q + 1)).hom (a ⊗ₜ[R] (L.d q (q + 1)).hom b) := by
  have e : (ιTensorObj K L p q m h ≫ (tensorObj K L).d m (m + 1)) ≫ tensorDesc φ (m + 1) =
      (K.d p (p + 1) ▷ L.X q) ≫ φ (p + 1) q +
        p.negOnePow • (K.X p ◁ L.d q (q + 1)) ≫ φ p (q + 1) := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) _ _ (by
        show p + 1 + q = m + 1; omega),
      mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ (by
        show p + (q + 1) = m + 1; omega),
      Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
      Category.assoc, ι_mapBifunctorDesc, ι_mapBifunctorDesc,
      show (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1 from rfl,
      one_smul]
    rfl
  exact congrArg (fun ψ => ModuleCat.Hom.hom ψ (a ⊗ₜ[R] b)) e

end CochainComplex

end
