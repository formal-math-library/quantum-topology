/-
The bicategory of bimodule categories is a strict 2-category.
-/
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Bimodule categories form a strict 2-category

For fixed tensor categories `C` and `D` the bimodule categories, the bimodule functors and the
bimodule transformations form a strict 2-category: bimodule functors are composed by composing
functors and lineators, which is associative and unital on the nose.

* `Checks.StrictBimodules.strict_bimodCatB`: the bicategory is strict in Mathlib's sense.
-/

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Checks.StrictBimodules

universe u

section Lineators

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]

/-- A left-linear structure of a functor is determined by its lineators `δₗ`. -/
theorem leftLinear_ext [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F : M ⥤ N}
    {l l' : F.LeftLinear C} (h : ∀ c m, l.δₗ c m = l'.δₗ c m) : l = l' := by
  have hμ : ∀ c m, l.μₗ c m = l'.μₗ c m := fun c m =>
    (cancel_mono (l'.δₗ c m)).1 (by
      rw [l'.μₗ_comp_δₗ c m, ← h c m, l.μₗ_comp_δₗ c m])
  obtain @⟨⟨μ⟩, ⟨δ⟩, _, _⟩ := l
  obtain @⟨⟨μ'⟩, ⟨δ'⟩, _, _⟩ := l'
  obtain rfl : μ = μ' := funext₂ hμ
  obtain rfl : δ = δ' := funext₂ h
  rfl

/-- A right-linear structure of a functor is determined by its lineators `δᵣ`. -/
theorem rightLinear_ext [MonoidalRightAction C M] [MonoidalRightAction C N] {F : M ⥤ N}
    {l l' : F.RightLinear C} (h : ∀ m c, l.δᵣ m c = l'.δᵣ m c) : l = l' := by
  have hμ : ∀ m c, l.μᵣ m c = l'.μᵣ m c := fun m c =>
    (cancel_mono (l'.δᵣ m c)).1 (by
      rw [l'.μᵣ_comp_δᵣ m c, ← h m c, l.μᵣ_comp_δᵣ m c])
  obtain @⟨⟨μ⟩, ⟨δ⟩, _, _⟩ := l
  obtain @⟨⟨μ'⟩, ⟨δ'⟩, _, _⟩ := l'
  obtain rfl : μ = μ' := funext₂ hμ
  obtain rfl : δ = δ' := funext₂ h
  rfl

end Lineators

variable {k : Type u} [Field k] {C D : TensCat k}

/-- Two cocontinuous bimodule functors are equal when their underlying functors and their
lineators are. -/
theorem hom_eq {M N : BimodCatB C D} {F G : M ⟶ N}
    (h : F.toBimoduleFunctor.toFunctor = G.toBimoduleFunctor.toFunctor)
    (hl : ∀ c x, HEq (δₗ F.toBimoduleFunctor.toFunctor (c : C.carrier) x)
      (δₗ G.toBimoduleFunctor.toFunctor c x))
    (hr : ∀ x d, HEq (δᵣ F.toBimoduleFunctor.toFunctor x (d : D.carrier))
      (δᵣ G.toBimoduleFunctor.toFunctor x d)) : F = G := by
  obtain @⟨@⟨T, l, r, _, _⟩, _⟩ := F
  obtain @⟨@⟨T', l', r', _, _⟩, _⟩ := G
  obtain rfl : T = T' := h
  obtain rfl : l = l' := leftLinear_ext fun c x => eq_of_heq (hl c x)
  obtain rfl : r = r' := rightLinear_ext fun x d => eq_of_heq (hr x d)
  rfl

/-- An isomorphism of equal bimodule functors is given by the equality when its components are. -/
theorem eq_eqToIso {M N : BimodCatB C D} {F G : M ⟶ N} (h : F = G) (e : F ≅ G)
    (he : ∀ x, e.hom.1.app x =
      eqToHom (congrArg (fun H : M ⟶ N => H.toBimoduleFunctor.toFunctor.obj x) h)) :
    e = eqToIso h := by
  subst h
  exact Iso.ext (TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext he)))

/-- The bimodule categories between two tensor categories, their bimodule functors and the
bimodule transformations form a strict 2-category. -/
theorem strict_bimodCatB : Bicategory.Strict (BimodCatB C D) where
  id_comp F := hom_eq rfl
    (fun c x => heq_of_eq ((congrArg (· ≫ δₗ F.toBimoduleFunctor.toFunctor c x)
      (F.toBimoduleFunctor.toFunctor.map_id _)).trans (Category.id_comp _)))
    (fun x d => heq_of_eq ((congrArg (· ≫ δᵣ F.toBimoduleFunctor.toFunctor x d)
      (F.toBimoduleFunctor.toFunctor.map_id _)).trans (Category.id_comp _)))
  comp_id _ := hom_eq rfl (fun _ _ => heq_of_eq (Category.comp_id _))
    (fun _ _ => heq_of_eq (Category.comp_id _))
  assoc _ _ H := hom_eq rfl
    (fun c _ => heq_of_eq ((congrArg (· ≫ δₗ H.toBimoduleFunctor.toFunctor c _)
      (H.toBimoduleFunctor.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)))
    (fun _ d => heq_of_eq ((congrArg (· ≫ δᵣ H.toBimoduleFunctor.toFunctor _ d)
      (H.toBimoduleFunctor.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)))
  leftUnitor_eqToIso _ := eq_eqToIso _ _ fun _ => rfl
  rightUnitor_eqToIso _ := eq_eqToIso _ _ fun _ => rfl
  associator_eqToIso _ _ _ := eq_eqToIso _ _ fun _ => rfl

end Checks.StrictBimodules
