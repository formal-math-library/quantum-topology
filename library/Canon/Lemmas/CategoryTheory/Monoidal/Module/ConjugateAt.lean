import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Conjugate automorphisms of an action and conjugate transformations of adjoints

Let a monoidal category act on the right on a category `M`.  Acting by an object `V` with a right
dual is left adjoint to acting by the dual.  So a natural automorphism `Γ` of the functor `- ⊙ᵣ V`
has a conjugate on the right adjoint `- ⊙ᵣ V*`, in the sense of Mathlib's `conjugateEquiv`.  The
relation `IsConjugateAt` of moment maps is this one, read at an object.

## Main statements

* `CategoryTheory.MonoidalCategory.MonoidalRightAction.isConjugateAt_iff_conjugateEquiv`
-/

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace CategoryTheory.MonoidalCategory.MonoidalRightAction

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- At the object `N` the automorphism `G` of the action is the conjugate of `Γ` exactly when, at
every right dual, it is the component at `N` of the transformation of right adjoints that is
conjugate to `Γ`. -/
theorem isConjugateAt_iff_conjugateEquiv (N : M) (Γ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (γ : ∀ V : A, actionRight M V ⟶ actionRight M V) (hγ : ∀ V m, (γ V).app m = (Γ m V).hom) :
    IsConjugateAt N Γ G ↔ ∀ (V : A) [HasRightDual V],
      (G N (Vᘁ : A)).hom =
        (conjugateEquiv (TensorCat.actionRightAdjunction M V Vᘁ)
          (TensorCat.actionRightAdjunction M V Vᘁ) (γ V)).app N := by
  refine forall₂_congr fun V _ => ?_
  have h := conjugateEquiv_counit (TensorCat.actionRightAdjunction M V Vᘁ)
    (TensorCat.actionRightAdjunction M V Vᘁ) (γ V) N
  rw [hγ] at h
  change (actionRight M V).map (G N (Vᘁ : A)).hom ≫
    (TensorCat.actionRightAdjunction M V Vᘁ).counit.app N =
      (Γ (N ⊙ᵣ (Vᘁ : A)) V).hom ≫ (TensorCat.actionRightAdjunction M V Vᘁ).counit.app N ↔ _
  exact ⟨fun e => ((TensorCat.actionRightAdjunction M V Vᘁ).homEquiv _ _).symm.injective
    ((Adjunction.homEquiv_counit _ _ _ _).trans
      ((e.trans h.symm).trans (Adjunction.homEquiv_counit _ _ _ _).symm)),
    fun e => by rw [e]; exact h⟩

end CategoryTheory.MonoidalCategory.MonoidalRightAction
