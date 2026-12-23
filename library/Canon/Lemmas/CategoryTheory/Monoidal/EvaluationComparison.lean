import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Evaluations compared by monoidal transformations

A monoidal transformation of evaluations moves an invertible composite along a morphism, as the
naturality of a unit of an adjunction does.

## Main results

* `CategoryTheory.isIso_whiskerLeft_of_transport`: the invertible composite.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {W : Type u₁} [Category.{v₁} W] [MonoidalCategory W] {A : Type u₂} [Category.{v₂} A]
  [MonoidalCategory A]

/-- A transformation of evaluations transports an isomorphism at the unit to an invertible
composite. -/
theorem isIso_whiskerLeft_of_transport (E E' : W ⥤ A) [E.Monoidal] [E'.Monoidal] (θ : E ⟶ E')
    [NatTrans.IsMonoidal θ] {x y z : W} (φ : x ⊗ y ≅ z) {t : A} (c : E'.obj z ⟶ t)
    (hc : IsIso (θ.app z ≫ c)) {a : A} (κ : E.obj x ≅ a) (κ' : E'.obj x ≅ a)
    (hκ : θ.app x ≫ κ'.hom = κ.hom) (u : 𝟙_ A ≅ E.obj y) :
    IsIso (a ◁ (u.hom ≫ θ.app y) ≫ κ'.inv ▷ E'.obj y ≫ μ E' x y ≫ E'.map φ.hom ≫ c) := by
  have hκ' : κ'.inv = κ.inv ≫ θ.app x := by
    rw [← cancel_mono κ'.hom, Category.assoc, hκ, Iso.inv_hom_id, Iso.inv_hom_id]
  have : a ◁ (u.hom ≫ θ.app y) ≫ κ'.inv ▷ E'.obj y ≫ μ E' x y ≫ E'.map φ.hom ≫ c =
      a ◁ u.hom ≫ κ.inv ▷ E.obj y ≫ μ E x y ≫ E.map φ.hom ≫ θ.app z ≫ c := by
    rw [hκ', MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight_assoc,
      whisker_exchange_assoc, ← tensorHom_def'_assoc (θ.app x) (θ.app y),
      ← NatTrans.IsMonoidal.tensor_assoc (τ := θ) x y, ← θ.naturality_assoc φ.hom]
  rw [this]
  infer_instance

end CategoryTheory
