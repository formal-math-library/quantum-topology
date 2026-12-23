import Canon.CategoryTheory.Monoidal.HigherAlgebra.RepLinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module

universe u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.HigherAlgebraRepLinearSanity

attribute [local instance] Bimod.monBicategory

/-- Unfolding (rfl): over finite-dimensional vector spaces `Rep` sends a finite-dimensional
algebra `A` to the category of its finite-dimensional left modules, `(A, 𝟙)`-bimodules in
`FGModuleCat K`.
Catches a represented object other than the ground algebra `𝟙`, or right modules.
Catalogue: qt-con-the-representation-2-functor-rep. -/
theorem repFG_obj (K : Type u) [Field K] (A : Mon (FGModuleCat.{u} K)) :
    letI : Quiver (Mon (FGModuleCat.{u} K))ᵒᵖ :=
      @Quiver.opposite _ (Bimod.monBicategory (C := FGModuleCat.{u} K)).toCategoryStruct.toQuiver
    (Bimod.rep (FGModuleCat.{u} K)).obj (Opposite.op A) =
      Cat.of (Bimod A (𝟙_ (Mon (FGModuleCat.{u} K)))) :=
  rfl

/-- The group algebra `ℚ[ℤ/2]` as a monoid object of finite-dimensional rational vector spaces:
unit the algebra map, multiplication the product of the algebra. -/
noncomputable def groupAlgebraZ2 : Mon (FGModuleCat.{0} ℚ) where
  X := FGModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
  mon :=
    { one := ObjectProperty.homMk
        (ModuleCat.ofHom (Algebra.linearMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))))
      mul := ObjectProperty.homMk
        (ModuleCat.ofHom (LinearMap.mul' ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))))
      one_mul := ObjectProperty.hom_ext _
        (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
          (AlgCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).one_mul
      mul_one := ObjectProperty.hom_ext _
        (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
          (AlgCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).mul_one
      mul_assoc := ObjectProperty.hom_ext _
        (ModuleCat.MonModuleEquivalenceAlgebra.inverseObj
          (AlgCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).mul_assoc }

/-- The regular left module of a monoid `A`, an `(A, 𝟙)`-bimodule: `A` acting on itself on the
left, the ground algebra acting on the right through the unit of `A`. -/
noncomputable def regularLeft {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [BraidedCategory C]
    (A : Mon C) : Bimod A (𝟙_ (Mon C)) :=
  (Bimod.regular A).restrictRight (default : Mon.trivial C ⟶ A)

/-- Example at the degenerate object `A = K` (the ground algebra): its regular left module is the
line. This is only the degenerate example.
Catalogue: qt-con-the-representation-2-functor-rep. -/
theorem repFG_unit_regular_finrank :
    Module.finrank ℚ (regularLeft (𝟙_ (Mon (FGModuleCat.{0} ℚ)))).X = 1 :=
  Module.finrank_self ℚ

/-- Example at `A = ℚ[ℤ/2]`: the value of `Rep` there holds the regular left module, a
two-dimensional space.
Catalogue: qt-con-the-representation-2-functor-rep. -/
theorem repFG_groupAlgebra_regular :
    letI : Quiver (Mon (FGModuleCat.{0} ℚ))ᵒᵖ :=
      @Quiver.opposite _ (Bimod.monBicategory (C := FGModuleCat.{0} ℚ)).toCategoryStruct.toQuiver
    ∃ N : (Bimod.rep (FGModuleCat.{0} ℚ)).obj (Opposite.op groupAlgebraZ2),
      Module.finrank ℚ (show Bimod groupAlgebraZ2 (𝟙_ (Mon (FGModuleCat.{0} ℚ))) from N).X = 2 :=
  ⟨regularLeft groupAlgebraZ2, by
    show Module.finrank ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = 2
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self]
    rfl⟩

#print axioms repFG_obj
#print axioms repFG_unit_regular_finrank
#print axioms repFG_groupAlgebra_regular

end CategoryTheory.HigherAlgebraRepLinearSanity
