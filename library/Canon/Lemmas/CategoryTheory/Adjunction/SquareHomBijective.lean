import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness out of free objects in a square of adjunctions

Let `L ⊣ R` and `L' ⊣ R'` be adjunctions, `Φ` fully faithful and `L ⋙ F ≅ Φ ⋙ L'`. Then `F` is
bijective on morphisms from objects `L X` to `Z` as soon as the exchange map `Φ (R Z) ⟶ R' (F Z)`
is invertible.

## Main results

* `CategoryTheory.Adjunction.map_bijective_of_isIso_exchangeMap`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {C' : Type u₃}
  [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D'] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R') {Φ : C ⥤ C'} {F : D ⥤ D'}
  (α : L ⋙ F ≅ Φ ⋙ L')

/-- `F` is bijective on morphisms from the image of `L` to an object at which the exchange map
is invertible. -/
theorem map_bijective_of_isIso_exchangeMap [Φ.Full] [Φ.Faithful] (X : C) (Z : D)
    [IsIso (exchangeMap adj adj' α.inv Z)] :
    Function.Bijective (F.map : (L.obj X ⟶ Z) → _) := by
  have key : ∀ g : X ⟶ R.obj Z, F.map ((adj.homEquiv X Z).symm g) =
      α.hom.app X ≫ (adj'.homEquiv _ _).symm (Φ.map g ≫ exchangeMap adj adj' α.inv Z) := fun g => by
    rw [exchangeMap, homEquiv_naturality_left_symm, Equiv.symm_apply_apply, homEquiv_counit,
      F.map_comp]
    have h := α.inv.naturality g
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h, Iso.hom_inv_id_app_assoc]
  let e : (X ⟶ R.obj Z) ≃ (F.obj (L.obj X) ⟶ F.obj Z) :=
    ((Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv.trans
      ((asIso (exchangeMap adj adj' α.inv Z)).homToEquiv)).trans
      ((adj'.homEquiv _ _).symm.trans (α.app X).symm.homFromEquiv)
  have : F.map = e ∘ adj.homEquiv X Z := funext fun f => by
    conv_lhs => rw [← (adj.homEquiv X Z).symm_apply_apply f]
    rw [key]
    simp [e]
  rw [this]
  exact e.bijective.comp (adj.homEquiv X Z).bijective

end CategoryTheory.Adjunction
