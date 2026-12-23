import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Base change of a category over another

For a functor `κ : 𝒟 ⥤ 𝒮` and a category `𝒳` over `𝒮` the base change has as objects those of `𝒳`
over the values of `κ`, and as morphisms the morphisms of `𝒳` over those of `κ`.

## Main definitions

* `CategoryTheory.Functor.BaseChange κ P`: the base change, with `BaseChange.toBase` and
  `BaseChange.toTotal`.
* `CategoryTheory.Functor.BaseChange.lift`: functors to the base change.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒮 : Type u₂} [Category.{v₂} 𝒮] {𝒳 : Type u₃}
  [Category.{v₃} 𝒳] (κ : 𝒟 ⥤ 𝒮) (P : 𝒳 ⥤ 𝒮)

/-- An object of `𝒳` over a value of `κ`. -/
structure BaseChange where
  /-- The object of `𝒟`. -/
  base : 𝒟
  /-- The object of `𝒳`. -/
  total : 𝒳
  obj_total : P.obj total = κ.obj base

namespace BaseChange

variable {κ P}

/-- A morphism of `𝒳` over a value of `κ`. -/
@[ext]
structure Hom (x y : BaseChange κ P) where
  /-- The morphism of `𝒟`. -/
  base : x.base ⟶ y.base
  /-- The morphism of `𝒳`. -/
  total : x.total ⟶ y.total
  isHomLift : P.IsHomLift (κ.map base) total

instance {x y : BaseChange κ P} (f : Hom x y) : P.IsHomLift (κ.map f.base) f.total :=
  f.isHomLift

@[simps]
instance : Category (BaseChange κ P) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, (κ.map_id x.base).symm ▸ IsHomLift.id x.obj_total⟩
  comp f g := ⟨f.base ≫ g.base, f.total ≫ g.total, (κ.map_comp f.base g.base).symm ▸ inferInstance⟩

variable (κ P) in
/-- The functor to `𝒟`. -/
@[simps]
def toBase : BaseChange κ P ⥤ 𝒟 where
  obj := base
  map := Hom.base

variable (κ P) in
/-- The functor to `𝒳`. -/
@[simps]
def toTotal : BaseChange κ P ⥤ 𝒳 where
  obj := total
  map := Hom.total

variable {𝒞 : Type u₄} [Category.{v₄} 𝒞]

variable (κ P) in
/-- A functor to `𝒳` over one to `𝒟`. -/
@[simps]
def lift (F : 𝒞 ⥤ 𝒟) (G : 𝒞 ⥤ 𝒳)
    (h : ∀ {a b : 𝒞} (f : a ⟶ b), P.IsHomLift (κ.map (F.map f)) (G.map f)) :
    𝒞 ⥤ BaseChange κ P where
  obj a := ⟨F.obj a, G.obj a,
    have := h (𝟙 a)
    IsHomLift.domain_eq P (κ.map (F.map (𝟙 a))) (G.map (𝟙 a))⟩
  map f := ⟨F.map f, G.map f, h f⟩

end BaseChange

end CategoryTheory.Functor
