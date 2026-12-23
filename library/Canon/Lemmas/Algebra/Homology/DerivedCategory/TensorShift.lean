import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorDual
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Shifts in derived categories are tensor products

In the derived category of an abelian category with a tensor product, the shifts are the tensor
products with the unit placed in other degrees. So these objects are invertible.

## Main results

* `DerivedTensor.nonempty_single_tensor_iso_shift`
* `DerivedTensor.nonempty_single_tensor_single`
-/

universe w v u

open CategoryTheory Limits MonoidalCategory DerivedCategory

namespace DerivedTensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]

attribute [local instance] complexMonoidal complexSymmetric monoidalCategory symmetricCategory
  braidedQ

/-- Shifts in the derived category are tensor products with the unit placed in another degree. -/
theorem nonempty_single_tensor_iso_shift (n : ℤ) (K : DerivedCategory C) :
    Nonempty ((singleFunctor C (-n)).obj (𝟙_ C) ⊗ K ≅ K⟦n⟧) := by
  let L := Q.objPreimage K
  let e : Q.obj L ≅ K := Q.objObjPreimageIso K
  let U : CochainComplex C ℤ := 𝟙_ _
  let a : (singleFunctor C (-n)).obj (𝟙_ C) ≅ Q.obj (U⟦n⟧) :=
    (((singleFunctors C).shiftIso n (-n) 0 (by lia)).app _).symm ≪≫
      ((Q.commShiftIso n).app U).symm
  let b : U⟦n⟧ ⊗ L ≅ (U ⊗ L)⟦n⟧ := CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor C) n
  exact ⟨(a ⊗ᵢ e.symm) ≪≫ Functor.Monoidal.μIso Q _ _ ≪≫
    Q.mapIso (b ≪≫ (shiftFunctor _ n).mapIso (λ_ L)) ≪≫ (Q.commShiftIso n).app L ≪≫
      (shiftFunctor _ n).mapIso e⟩

/-- The unit placed in another degree is invertible for the tensor product. -/
theorem nonempty_single_tensor_single (n : ℤ) :
    Nonempty ((singleFunctor C (-n)).obj (𝟙_ C) ⊗ (singleFunctor C n).obj (𝟙_ C) ≅
      𝟙_ (DerivedCategory C)) := by
  obtain ⟨e⟩ := nonempty_single_tensor_iso_shift n ((singleFunctor C n).obj (𝟙_ C))
  exact ⟨e ≪≫ ((singleFunctors C).shiftIso n 0 n (add_zero n)).app _ ≪≫ (unitIso C).symm⟩

end DerivedTensor
