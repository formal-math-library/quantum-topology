/-
The bicategory of symmetric monoidal homomorphisms and Mathlib's bicategory of pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Forgetting the symmetric monoidal structures

For symmetric monoidal bicategories `M`, `M′` a pseudofunctor leads from the bicategory
`SymBicat(M, M′)` to Mathlib's bicategory of pseudofunctors `M → M′`, strong transformations and
modifications.  It keeps identities and composites, and its 2-morphisms are the modifications that
are compatible with the tensor constraints and the unit constraints.

## Main definitions

* `CategoryTheory.Bicategory.SymMonBicat.forget`: this pseudofunctor.

## Main results

* `CategoryTheory.Bicategory.SymMonBicat.forget_map₂_injective` and
  `CategoryTheory.Bicategory.SymMonBicat.exists_forget_map₂_eq_iff`: its 2-morphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SymMonBicat

variable (M : SymMonBicat.{w₁, v₁, u₁}) (M' : SymMonBicat.{w₂, v₂, u₂})

/-- The pseudofunctor from `SymBicat(M, M′)` to the bicategory of pseudofunctors `M → M′` that
forgets the symmetric monoidal structures. -/
def forget : Pseudofunctor (SymmetricMonoidalHomomorphism M M')
    (Pseudofunctor M.carrier M'.carrier) where
  obj H := H.toPseudofunctor
  map θ := θ.toStrongTrans
  map₂ μ := ⟨μ.toModification⟩
  mapId H := Iso.refl _
  mapComp θ θ' := Iso.refl _
  map₂_whisker_left f _ _ μ := by
    refine Eq.symm ((Category.id_comp _).trans (Eq.trans (Category.comp_id _) ?_))
    rfl
  map₂_whisker_right μ h := by
    refine Eq.symm ((Category.id_comp _).trans (Eq.trans (Category.comp_id _) ?_))
    rfl
  map₂_associator f g h := by
    ext a
    change (α_ (f.app a) (g.app a) (h.app a)).hom = 𝟙 _ ≫ 𝟙 (f.app a ≫ g.app a) ▷ h.app a ≫
      (α_ (f.app a) (g.app a) (h.app a)).hom ≫ f.app a ◁ 𝟙 (g.app a ≫ h.app a) ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    ext a
    change (λ_ (f.app a)).hom = 𝟙 _ ≫ 𝟙 (𝟙 _) ▷ f.app a ≫ (λ_ (f.app a)).hom
    simp
  map₂_right_unitor f := by
    ext a
    change (ρ_ (f.app a)).hom = 𝟙 _ ≫ f.app a ◁ 𝟙 (𝟙 _) ≫ (ρ_ (f.app a)).hom
    simp

variable {M M'} {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}

/-- Symmetric monoidal modifications with the same underlying modification are equal. -/
theorem forget_map₂_injective (θ θ' : H₁ ⟶ H₂) :
    Function.Injective fun μ : θ ⟶ θ' => (forget M M').map₂ μ :=
  fun _ _ h => modification_ext fun a => congrArg (fun Γ => Γ.as.app a) h

/-- A modification between the underlying transformations is a 2-morphism of `SymBicat(M, M′)`
exactly when it is compatible with the tensor constraints and the unit constraints. -/
theorem exists_forget_map₂_eq_iff {θ θ' : H₁ ⟶ H₂}
    (Γ : (forget M M').map θ ⟶ (forget M M').map θ') :
    (∃ μ : θ ⟶ θ', (forget M M').map₂ μ = Γ) ↔
      (∀ a b : M.carrier,
        M'.monoidal.tensor.map₂ (Γ.as.app a ×ₘ Γ.as.app b) ▷ H₂.χ.hom.app (a, b) ≫
            (θ'.tensorMod a b).hom =
          (θ.tensorMod a b).hom ≫ H₁.χ.hom.app (a, b) ◁ Γ.as.app (M.monoidal.tensorObj a b)) ∧
        H₁.ι.hom ◁ Γ.as.app M.monoidal.tensorUnit.unit ≫ θ'.unitMod.hom = θ.unitMod.hom := by
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.tensor_comm, μ.unit_comm⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨Γ.as, h, h'⟩, rfl⟩

end CategoryTheory.Bicategory.SymMonBicat
