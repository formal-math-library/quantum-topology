import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Representable morphisms of categories over a base

A category over `𝒮` is a category with a functor to `𝒮` (`BasedCategory 𝒮`), and a morphism of
such is a functor commuting with the projections (`𝒳 ⥤ᵇ 𝒴`). An object `S` of `𝒮` gives the
slice `𝒮/S` over `𝒮`, and two morphisms `t : 𝒳 ⥤ᵇ 𝒴`, `y : 𝒵 ⥤ᵇ 𝒴` have a 2-fibered product
`𝒳 ×_𝒴 𝒵`. The morphism `t` is representable when each of its base changes to a slice is
equivalent to a slice.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory.BasedFunctor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : BasedCategory.{v₂, u₂} 𝒮}
  {𝒴 : BasedCategory.{v₃, u₃} 𝒮} {𝒵 : BasedCategory.{v₄, u₄} 𝒮}

namespace IsRepresentable

/-- The object `S` of the base as a category over the base: the slice `𝒮/S`, whose objects are
the arrows `U ⟶ S`, with the functor that takes `U ⟶ S` to `U`. -/
abbrev space (S : 𝒮) : BasedCategory.{v₁, max u₁ v₁} 𝒮 :=
  BasedCategory.ofFunctor (Over.forget S)

/-- The objects of the 2-fibered product `𝒳 ×_𝒴 𝒵` of `t : 𝒳 ⥤ᵇ 𝒴` and `y : 𝒵 ⥤ᵇ 𝒴`: an object
`a` of `𝒳`, an object `b` of `𝒵` and an isomorphism `t a ≅ y b` of `𝒴` that lies over an
identity of the base. -/
def FiberProduct (t : 𝒳 ⥤ᵇ 𝒴) (y : 𝒵 ⥤ᵇ 𝒴) : Type (max u₂ u₄ v₃) :=
  Σ (a : 𝒳.obj) (b : 𝒵.obj), {e : t.obj a ≅ y.obj b // 𝒴.p.IsHomLift (𝟙 (𝒵.p.obj b)) e.hom}

namespace FiberProduct

variable {t : 𝒳 ⥤ᵇ 𝒴} {y : 𝒵 ⥤ᵇ 𝒴}

/-- The component in `𝒳` of an object of the 2-fibered product. -/
def fst (X : FiberProduct t y) : 𝒳.obj :=
  X.1

/-- The component in `𝒵` of an object of the 2-fibered product. -/
def snd (X : FiberProduct t y) : 𝒵.obj :=
  X.2.1

/-- The isomorphism between the images in `𝒴` of the two components. -/
def iso (X : FiberProduct t y) : t.obj X.fst ≅ y.obj X.snd :=
  X.2.2.1

/-- The morphisms of the 2-fibered product: a morphism of `𝒳` and a morphism of `𝒵` between the
components, whose images in `𝒴` correspond under the two isomorphisms. -/
def Hom (X X' : FiberProduct t y) : Type (max v₂ v₄) :=
  {f : (X.fst ⟶ X'.fst) × (X.snd ⟶ X'.snd) // t.map f.1 ≫ X'.iso.hom = X.iso.hom ≫ y.map f.2}

/-- The component in `𝒳` of a morphism of the 2-fibered product. -/
def Hom.fst {X X' : FiberProduct t y} (f : Hom X X') : X.fst ⟶ X'.fst :=
  f.1.1

/-- The component in `𝒵` of a morphism of the 2-fibered product. -/
def Hom.snd {X X' : FiberProduct t y} (f : Hom X X') : X.snd ⟶ X'.snd :=
  f.1.2

/-- The images in `𝒴` of the two components of a morphism correspond. -/
theorem Hom.w {X X' : FiberProduct t y} (f : Hom X X') :
    t.map f.fst ≫ X'.iso.hom = X.iso.hom ≫ y.map f.snd :=
  f.2

instance : Category (FiberProduct t y) where
  Hom := Hom
  id X := ⟨(𝟙 X.fst, 𝟙 X.snd), by simp⟩
  comp {X X' X''} f g := ⟨(f.fst ≫ g.fst, f.snd ≫ g.snd), by
    change t.map (f.fst ≫ g.fst) ≫ X''.iso.hom = X.iso.hom ≫ y.map (f.snd ≫ g.snd)
    rw [Functor.map_comp, Category.assoc, g.w, ← Category.assoc, f.w, Category.assoc,
      Functor.map_comp]⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

variable (t y)

/-- The projection of the 2-fibered product to `𝒵`. -/
def sndFunctor : FiberProduct t y ⥤ 𝒵.obj where
  obj X := X.snd
  map f := f.snd

end FiberProduct

/-- The 2-fibered product `𝒳 ×_𝒴 𝒵` as a category over the base, through `𝒵`. -/
abbrev fiberProduct (t : 𝒳 ⥤ᵇ 𝒴) (y : 𝒵 ⥤ᵇ 𝒴) : BasedCategory.{max v₂ v₄, max u₂ u₄ v₃} 𝒮 :=
  BasedCategory.ofFunctor (FiberProduct.sndFunctor t y ⋙ 𝒵.p)

end IsRepresentable

/-- A morphism `t : 𝒳 ⥤ᵇ 𝒴` of categories over `𝒮` is *representable* when for every object `S`
of `𝒮` and every morphism `y` from the slice `𝒮/S` to `𝒴`, the 2-fibered product `𝒳 ×_𝒴 (𝒮/S)`
is equivalent to the slice `𝒮/T` of some object `T` of `𝒮`: some functor over `𝒮` from the
product to that slice is an equivalence of categories.

See more: fht-consistent-orientation-moduli p.6
Convention: stated for all categories over `𝒮` (a stack is one fibered in groupoids with descent; the topology is not used). The space `S` is the slice `𝒮/S`; an equivalence is a functor over `𝒮` that is an equivalence of categories. -/
def IsRepresentable (t : 𝒳 ⥤ᵇ 𝒴) : Prop :=
  ∀ (S : 𝒮) (y : IsRepresentable.space S ⥤ᵇ 𝒴),
    ∃ (T : 𝒮) (F : IsRepresentable.fiberProduct t y ⥤ᵇ IsRepresentable.space T),
      F.toFunctor.IsEquivalence

end CategoryTheory.BasedFunctor
