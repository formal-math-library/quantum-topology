/-
The opposite of a bimonad, on the same category with the tensor product reversed.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.CategoryTheory.Monoidal.Opposites

/-!
# The opposite of a bimonad

Bruguières and Virelizier view a bimonad `T` on `(C, ⊗, 𝟙)` as a bimonad on the same category with
the reversed tensor product, with `T₂(X, Y)` replaced by `T₂(Y, X)` and the same `T₀`, and note that
its modules are the modules of `T` with the reversed tensor product.  `CategoryTheory.Monad.mop`
lives on Mathlib's monoidal opposite, a copy of the category.  Here the source's bimonad is written
down on `C` itself and the two are compared.

## Main results

* `Checks.OppositeBimonad.mop_eq_reversed`: the two bimonads correspond.
* `Checks.OppositeBimonad.monoidalCategory_reversed`: the modules are the reversed modules.
* `Checks.OppositeBimonad.eq_reversedOplaxMonoidal`: the modules determine the comonoidal structure.
-/

universe v u

namespace Checks.OppositeBimonad

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (T : Monad C) [T.toFunctor.OplaxMonoidal]

/-- The comonoidal structure of the source's opposite bimonad: for the reversed tensor product,
`T₂(Y, X)` in the place of `T₂(X, Y)`, and `T₀`. -/
@[instance_reducible]
def reversedOplaxMonoidal :
    @Functor.OplaxMonoidal C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor :=
  @Functor.OplaxMonoidal.mk C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor
    (Functor.OplaxMonoidal.η T.toFunctor)
    (fun X Y => Functor.OplaxMonoidal.δ T.toFunctor Y X)
    (fun f X => Functor.OplaxMonoidal.δ_natural_right T.toFunctor X f)
    (fun X f => Functor.OplaxMonoidal.δ_natural_left T.toFunctor f X)
    (fun X Y Z => Functor.OplaxMonoidal.associativity_inv T.toFunctor Z Y X)
    (fun X => Functor.OplaxMonoidal.right_unitality T.toFunctor X)
    (fun X => Functor.OplaxMonoidal.left_unitality T.toFunctor X)

/-- The opposite of a bimonad is a bimonad for the reversed tensor product, and conversely. -/
theorem isBimonad_reversed_iff :
    @Monad.IsBimonad C _ (reversedTensor C) T (reversedOplaxMonoidal T) ↔ T.IsBimonad :=
  ⟨fun h =>
    { unit_δ := fun X Y => h.unit_δ Y X
      unit_counit := h.unit_counit
      mul_δ := fun X Y => h.mul_δ Y X
      mul_counit := h.mul_counit },
  fun h =>
    @Monad.IsBimonad.mk C _ (reversedTensor C) T (reversedOplaxMonoidal T)
      (fun X Y => h.unit_δ Y X) h.unit_counit (fun X Y => h.mul_δ Y X) h.mul_counit⟩

/-- `CategoryTheory.Monad.mop` is the source's bimonad, seen through `X ↦ mop X`, which is an
isomorphism of `C` with the reversed tensor product onto the monoidal opposite: the functor, the
unit, the multiplication, `T₂` and `T₀` correspond. -/
theorem mop_eq_reversed (X Y : C) :
    MonoidalOpposite.mop X ⊗ MonoidalOpposite.mop Y =
        MonoidalOpposite.mop ((reversedTensor C).tensorObj X Y) ∧
      mopFunctor C ⋙ T.mop.toFunctor = T.toFunctor ⋙ mopFunctor C ∧
      T.mop.η.app (MonoidalOpposite.mop X) = (T.η.app X).mop ∧
      T.mop.μ.app (MonoidalOpposite.mop X) = (T.μ.app X).mop ∧
      Functor.OplaxMonoidal.δ T.mop.toFunctor (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y) =
        (@Functor.OplaxMonoidal.δ C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor
          (reversedOplaxMonoidal T) X Y).mop ∧
      Functor.OplaxMonoidal.η T.mop.toFunctor =
        (@Functor.OplaxMonoidal.η C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor
          (reversedOplaxMonoidal T)).mop :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The source's last clause: the modules of the opposite bimonad are the modules of the bimonad
with the reversed tensor product, an equality of monoidal structures on one category. -/
theorem monoidalCategory_reversed [h : T.IsBimonad] :
    @Monad.Algebra.monoidalCategory C _ (reversedTensor C) T (reversedOplaxMonoidal T)
        ((isBimonad_reversed_iff T).2 h) =
      @reversedTensor T.Algebra _ Monad.Algebra.monoidalCategory :=
  rfl

/-- That clause determines the opposite bimonad: the comonoidal structure above is the only one on
`T` for the reversed tensor product that gives a bimonad with these modules. -/
theorem eq_reversedOplaxMonoidal [T.IsBimonad]
    (o : @Functor.OplaxMonoidal C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor)
    (ho : @Monad.IsBimonad C _ (reversedTensor C) T o)
    (h : @Monad.Algebra.monoidalCategory C _ (reversedTensor C) T o ho =
      @reversedTensor T.Algebra _ Monad.Algebra.monoidalCategory) :
    o = reversedOplaxMonoidal T := by
  let d : ∀ X Y : C, T.obj (Y ⊗ X) ⟶ T.obj Y ⊗ T.obj X :=
    @Functor.OplaxMonoidal.δ C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor o
  let e : T.obj (𝟙_ C) ⟶ 𝟙_ C :=
    @Functor.OplaxMonoidal.η C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor o
  have hδ (M N : T.Algebra) : d M.A N.A ≫ (N.a ⊗ₘ M.a) =
      Functor.OplaxMonoidal.δ T.toFunctor N.A M.A ≫ (N.a ⊗ₘ M.a) :=
    eq_of_heq (Monad.Algebra.mk.inj (congrArg (fun m => m.tensorObj M N) h)).2
  have hη : e = Functor.OplaxMonoidal.η T.toFunctor :=
    eq_of_heq (Monad.Algebra.mk.inj (congrArg (fun m => m.tensorUnit) h)).2
  have key (X Y : C) : d X Y = Functor.OplaxMonoidal.δ T.toFunctor Y X := by
    have hd : d X Y ≫ (T.map (T.η.app Y) ⊗ₘ T.map (T.η.app X)) =
        T.map (T.η.app Y ⊗ₘ T.η.app X) ≫ d (T.obj X) (T.obj Y) :=
      @Functor.OplaxMonoidal.δ_natural C _ (reversedTensor C) C _ (reversedTensor C) T.toFunctor o
        _ _ _ _ (T.η.app X) (T.η.app Y)
    have hfree : d (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
        Functor.OplaxMonoidal.δ T.toFunctor (T.obj Y) (T.obj X) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) :=
      hδ (T.free.obj X) (T.free.obj Y)
    have hunit : (T.map (T.η.app Y) ⊗ₘ T.map (T.η.app X)) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
        𝟙 (T.obj Y ⊗ T.obj X) := by
      rw [tensorHom_comp_tensorHom, T.right_unit, T.right_unit, id_tensorHom_id]
      rfl
    rw [← Category.comp_id (d X Y), ← hunit, reassoc_of% hd, hfree,
      ← Functor.OplaxMonoidal.δ_natural_assoc, hunit, Category.comp_id]
  exact Functor.OplaxMonoidal.ext hη (funext₂ key)

end

end Checks.OppositeBimonad
