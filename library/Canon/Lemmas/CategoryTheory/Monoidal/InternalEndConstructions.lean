import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.Lemmas.InternalEnd.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Algebras of internal endomorphisms from adjoints, and of zero objects

Let a monoidal category `C` act on a category `M`.

* `TensorCat.InternalEnd.ofHasInternalHom`: when the functors `Z ↦ Z ⊙ₗ m` have right adjoints
  (`CategoryTheory.MonoidalCategory.MonoidalLeftAction.HasInternalHom`), the values of the
  adjoints with the algebra structure of composition are algebras of internal endomorphisms in
  the sense of `TensorCat.InternalEnd`.
* `TensorCat.InternalEnd.ofIsZero`: a zero object of `C` is an algebra of internal
  endomorphisms of a zero object of `M`.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat.InternalEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- When every functor `Z ↦ Z ⊙ₗ m` has a right adjoint, the value at `m` of the right adjoint
of `Z ↦ Z ⊙ₗ m`, with the algebra structure of composition, is an algebra of internal
endomorphisms of `m`: the adjunction gives the representing bijections. -/
noncomputable def ofHasInternalHom [HasInternalHom C M] (m : M) : InternalEnd C m where
  obj := (internalHomFunctor C m).obj m
  homEquiv Z := (internalHomAdjunction C m).homEquiv Z m
  homEquiv_naturality f g := (internalHomAdjunction C m).homEquiv_naturality_left f g
  monObj := internalEndMonObj C m
  mul_one_eq := by
    refine ⟨?_, rfl⟩
    have h : internalHomEv C m m =
        ((internalHomAdjunction C m).homEquiv ((internalHomFunctor C m).obj m) m).symm (𝟙 _) := by
      rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact congrArg (fun e : (internalHomFunctor C m).obj m ⊙ₗ m ⟶ m =>
      (internalHomAdjunction C m).homEquiv _ _ ((αₗ _ _ m).hom ≫ _ ⊴ₗ e ≫ e)) h

/-- A zero object of `C` is an algebra of internal endomorphisms of a zero object of `M`: both
sets of morphisms have one element. -/
noncomputable def ofIsZero {X : M} {Z₀ : C} (hX : IsZero X) (hZ : IsZero Z₀) : InternalEnd C X where
  obj := Z₀
  homEquiv Z :=
    { toFun := fun _ => hZ.from_ Z
      invFun := fun _ => hX.from_ (Z ⊙ₗ X)
      left_inv := fun _ => hX.eq_of_tgt _ _
      right_inv := fun _ => hZ.eq_of_tgt _ _ }
  homEquiv_naturality _ _ := hZ.eq_of_tgt _ _
  monObj :=
    { one := hZ.from_ _
      mul := hZ.from_ _
      one_mul := hZ.eq_of_tgt _ _
      mul_one := hZ.eq_of_tgt _ _
      mul_assoc := hZ.eq_of_tgt _ _ }
  mul_one_eq := ⟨hZ.eq_of_tgt _ _, hZ.eq_of_tgt _ _⟩

/-- The object of the algebra of internal endomorphisms of a zero object made from a zero object
`Z₀` is `Z₀`. -/
theorem ofIsZero_obj {X : M} {Z₀ : C} (hX : IsZero X) (hZ : IsZero Z₀) :
    (ofIsZero C hX hZ).obj = Z₀ :=
  rfl

end TensorCat.InternalEnd
