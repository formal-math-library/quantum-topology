/-
The Frobenius–Perron dimension of the category of bimodules over an algebra.
-/
import Canon.Lemmas.Bimod.FreeLinear
import Canon.Lemmas.Bimod.FreeTensor
import Canon.Lemmas.TensorCat.FreeFunctorFPdim

/-!
# The Frobenius–Perron dimension of a category of bimodules

For an algebra `A` of a fusion category `C` whose bimodules form a fusion category, the
category of `A`-`A`-bimodules has the Frobenius–Perron dimension of `C`
(`TensorCat.BimodCatB.FPdimCat_eq`).

The proof applies the Frobenius–Perron count `TensorCat.FPdimCat_eq_of_free` to the free
bimodule functor `Bimod.freeFunctor`, `X ↦ A ⊗ (X ⊗ A)`, and the underlying object of a
bimodule: the morphisms of bimodules out of a free bimodule are the morphisms out of its
generating object (`Bimod.finrank_free_hom`), a bimodule with zero underlying object is zero
(`Bimod.isZero_of_isZero_X`), and the tensor product over `A` of the free bimodules on `X` and
`Y` is the free bimodule on `X ⊗ (A ⊗ Y)` (`TensorCat.BimodCatB.nonempty_free_tensor_free_iso`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C)

/-- The free bimodule functor: an object `X` goes to the free `A`-`B`-bimodule `A ⊗ (X ⊗ B)`
and a morphism `f` to the morphism of bimodules `a ⊗ x ⊗ b ↦ a ⊗ f x ⊗ b`. -/
@[simps]
def freeFunctor : C ⥤ Bimod A B where
  obj X := free A B X
  map {_ Y} f := freeLift (f ≫ freeUnit A B Y)
  map_id X := by rw [Category.id_comp, freeLift_freeUnit]
  map_comp f g := by
    rw [freeLift_comp, Category.assoc, Category.assoc, freeUnit_freeLift_hom]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The free bimodule functor is additive. -/
instance freeFunctor_additive : (freeFunctor A B).Additive where
  map_add {X Y f g} := by
    apply free_hom_ext
    change freeUnit A B X ≫ (freeLift ((f + g) ≫ freeUnit A B Y)).hom =
      freeUnit A B X ≫ ((freeLift (f ≫ freeUnit A B Y)).hom + (freeLift (g ≫ freeUnit A B Y)).hom)
    rw [freeUnit_freeLift_hom, Preadditive.comp_add, freeUnit_freeLift_hom,
      freeUnit_freeLift_hom, Preadditive.add_comp]

/-- A bimodule whose underlying object is zero is zero. -/
theorem isZero_of_isZero_X {A B : Mon C} (M : Bimod A B) (h : IsZero M.X) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  exact Bimod.hom_ext _ _ (h.eq_of_src _ _)

end Bimod

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [CharZero k] in
/-- **The Frobenius–Perron dimension of a category of bimodules.**  The bimodules over an
algebra `A` of a fusion category `C`, when they form a fusion category, have the
Frobenius–Perron dimension of `C`. -/
theorem BimodCatB.FPdimCat_eq (A : Mon C) [IsFusion k (BimodCatB A)] :
    FPdimCat k (BimodCatB A) = FPdimCat k C := by
  let F : C ⥤ BimodCatB A := Bimod.freeFunctor A A
  have : F.Additive := Bimod.freeFunctor_additive A A
  refine FPdimCat_eq_of_free k F (fun M : BimodCatB A => M.X) ?_ ?_ ?_
  · intro X Y
    exact BimodCatB.nonempty_free_tensor_free_iso A X Y
  · intro X M
    exact Bimod.finrank_free_hom k A A X (show Bimod A A from M)
  · intro M hM hX
    exact hM (Bimod.isZero_of_isZero_X (A := A) (B := A) M hX)

end TensorCat
