/-
Constant pseudofunctors, and pseudofunctors with constraints replaced by equal ones.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Constant pseudofunctors and copies of pseudofunctors

* `Pseudofunctor.constPt x`: the pseudofunctor out of the terminal bicategory with value `x`.
* `Pseudofunctor.copy`: a pseudofunctor with its constraint cells replaced by equal ones.
* `Pseudofunctor.copyEquivalence`: an adjoint equivalence out of `F`, as one out of a copy
  of `F`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The pseudofunctor out of the terminal bicategory with value `x`: its 1-morphism goes to
`𝟙 x` and its 2-morphism to the identity. -/
def constPt (x : C) : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ C where
  obj _ := x
  map _ := 𝟙 x
  map₂ _ := 𝟙 (𝟙 x)
  mapId _ := Iso.refl _
  mapComp _ _ := (ρ_ (𝟙 x)).symm
  map₂_whisker_left _ _ _ _ := by simp
  map₂_whisker_right _ _ := by simp
  map₂_associator _ _ _ := by simp
  map₂_left_unitor _ := by simp
  map₂_right_unitor _ := by simp

/-- A pseudofunctor with its unit and composition constraints replaced by equal ones. -/
def copy (F : B ⥤ᵖ C) (mapId' : ∀ a : B, F.map (𝟙 a) ≅ 𝟙 (F.obj a))
    (mapComp' : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) ≅ F.map f ≫ F.map g)
    (hId : ∀ a, mapId' a = F.mapId a)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), mapComp' f g = F.mapComp f g) :
    B ⥤ᵖ C where
  toPrelaxFunctor := F.toPrelaxFunctor
  mapId := mapId'
  mapComp := mapComp'
  map₂_whisker_left f _ _ η := by rw [hComp, hComp]; exact F.map₂_whisker_left f η
  map₂_whisker_right η h := by rw [hComp, hComp]; exact F.map₂_whisker_right η h
  map₂_associator f g h := by simp only [hComp]; exact F.map₂_associator f g h
  map₂_left_unitor f := by rw [hComp, hId]; exact F.map₂_left_unitor f
  map₂_right_unitor f := by rw [hComp, hId]; exact F.map₂_right_unitor f

variable {F G : B ⥤ᵖ C} {mapId' : ∀ a : B, F.map (𝟙 a) ≅ 𝟙 (F.obj a)}
  {mapComp' : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) ≅ F.map f ≫ F.map g}
  (hId : ∀ a, mapId' a = F.mapId a)
  (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), mapComp' f g = F.mapComp f g)

/-- A strong transformation out of a pseudofunctor, as one out of a copy of it with equal
constraints: the same components and naturality cells. -/
def copyHom (σ : F ⟶ G) : F.copy mapId' mapComp' hId hComp ⟶ G where
  app := σ.app
  naturality := σ.naturality
  naturality_naturality := σ.naturality_naturality
  naturality_id := fun a => by
    obtain rfl : mapId' = F.mapId := funext hId
    exact σ.naturality_id a
  naturality_comp := fun f g => by
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact σ.naturality_comp f g

/-- A strong transformation into a pseudofunctor, as one into a copy of it with equal
constraints: the same components and naturality cells. -/
def copyInv (σ : G ⟶ F) : G ⟶ F.copy mapId' mapComp' hId hComp where
  app := σ.app
  naturality := σ.naturality
  naturality_naturality := σ.naturality_naturality
  naturality_id := fun a => by
    obtain rfl : mapId' = F.mapId := funext hId
    exact σ.naturality_id a
  naturality_comp := fun f g => by
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact σ.naturality_comp f g

/-- An invertible modification `𝟙 F ≅ σ ≫ τ`, for the copies of `σ` and `τ` at a copy of `F`
with equal constraints: the same components. -/
def copyUnit (σ : F ⟶ G) (τ : G ⟶ F) (u : 𝟙 F ≅ σ ≫ τ) :
    𝟙 (F.copy mapId' mapComp' hId hComp) ≅ copyHom hId hComp σ ≫ copyInv hId hComp τ where
  hom := ⟨{ app := fun a => u.hom.as.app a
            naturality := fun f => by
              obtain rfl : mapId' = F.mapId := funext hId
              obtain rfl : @mapComp' = @F.mapComp := by
                funext a b c f g
                exact hComp f g
              exact u.hom.as.naturality f }⟩
  inv := ⟨{ app := fun a => u.inv.as.app a
            naturality := fun f => by
              obtain rfl : mapId' = F.mapId := funext hId
              obtain rfl : @mapComp' = @F.mapComp := by
                funext a b c f g
                exact hComp f g
              exact u.inv.as.naturality f }⟩
  hom_inv_id := by
    obtain rfl : mapId' = F.mapId := funext hId
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact u.hom_inv_id
  inv_hom_id := by
    obtain rfl : mapId' = F.mapId := funext hId
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact u.inv_hom_id

/-- An invertible modification `τ ≫ σ ≅ 𝟙 G`, for the copies of `σ` and `τ` at a copy of `F`
with equal constraints: the same components. -/
def copyCounit (σ : F ⟶ G) (τ : G ⟶ F) (u : τ ≫ σ ≅ 𝟙 G) :
    copyInv hId hComp τ ≫ copyHom hId hComp σ ≅ 𝟙 G where
  hom := ⟨{ app := fun a => u.hom.as.app a
            naturality := fun f => by
              obtain rfl : mapId' = F.mapId := funext hId
              obtain rfl : @mapComp' = @F.mapComp := by
                funext a b c f g
                exact hComp f g
              exact u.hom.as.naturality f }⟩
  inv := ⟨{ app := fun a => u.inv.as.app a
            naturality := fun f => by
              obtain rfl : mapId' = F.mapId := funext hId
              obtain rfl : @mapComp' = @F.mapComp := by
                funext a b c f g
                exact hComp f g
              exact u.inv.as.naturality f }⟩
  hom_inv_id := by
    obtain rfl : mapId' = F.mapId := funext hId
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact u.hom_inv_id
  inv_hom_id := by
    obtain rfl : mapId' = F.mapId := funext hId
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact u.inv_hom_id

/-- An adjoint equivalence out of a pseudofunctor, as one out of a copy of it with equal
constraints: all of its components are the same cells. -/
def copyEquivalence (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (F.copy mapId' mapComp' hId hComp) G where
  hom := copyHom hId hComp e.hom
  inv := copyInv hId hComp e.inv
  unit := copyUnit hId hComp e.hom e.inv e.unit
  counit := copyCounit hId hComp e.hom e.inv e.counit
  left_triangle := by
    obtain rfl : mapId' = F.mapId := funext hId
    obtain rfl : @mapComp' = @F.mapComp := by
      funext a b c f g
      exact hComp f g
    exact e.left_triangle

end Pseudofunctor

end CategoryTheory
