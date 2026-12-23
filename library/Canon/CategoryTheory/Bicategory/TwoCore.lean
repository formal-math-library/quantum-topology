/-
The core of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Basic

/-!
# The core of a bicategory

The core of a bicategory `B` is the sub-bicategory of `B` with all the objects of `B`, with the
equivalences of `B` as 1-morphisms and with the invertible 2-morphisms of `B` between
equivalences as 2-morphisms.

## Main definitions

* `CategoryTheory.Bicategory.TwoCore B`: the type of objects of the core of `B`, a copy of `B`.
* `CategoryTheory.Bicategory.TwoCore.bicategory`: the core of `B`, as a bicategory on
  `TwoCore B`.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An identity 1-morphism is an equivalence. -/
theorem IsEquivalence.id (a : B) : IsEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨(λ_ (𝟙 a)).symm⟩, ⟨λ_ (𝟙 a)⟩⟩

/-- A composite of two equivalences is an equivalence. -/
theorem IsEquivalence.comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : IsEquivalence f)
    (hg : IsEquivalence g) : IsEquivalence (f ≫ g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact ⟨g' ≫ f',
    ⟨η ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso η' f' ≪≫ α_ g g' f') ≪≫
      (α_ f g (g' ≫ f')).symm⟩,
    ⟨α_ g' f' (f ≫ g) ≪≫ whiskerLeftIso g' ((α_ f' f g).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g) ≪≫
      ε'⟩⟩

variable (B) in
/-- The type of objects of the core of the bicategory `B`: a copy of the type of objects
of `B`. -/
def TwoCore : Type u :=
  B

namespace TwoCore

/-- An object of `B`, seen as an object of the core of `B`. -/
def of (a : B) : TwoCore B :=
  a

/-- The object of `B` underlying an object of the core of `B`. -/
def as (a : TwoCore B) : B :=
  a

/-- The 1-morphisms of the core of `B` are the 1-morphisms of `B` that are equivalences, with
the identities and the composition of `B`. -/
@[reducible]
def categoryStruct : CategoryStruct.{v} (TwoCore B) where
  Hom a b := {f : a.as ⟶ b.as // IsEquivalence f}
  id a := ⟨𝟙 a.as, IsEquivalence.id a.as⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩

attribute [local instance] categoryStruct

/-- The 2-morphisms of the core of `B` between two equivalences are the invertible 2-morphisms
of `B` between them, each given together with its inverse as an isomorphism. -/
@[reducible]
def homCategory (a b : TwoCore B) : Category.{w} (a ⟶ b) where
  Hom f g := f.1 ≅ g.1
  id f := Iso.refl f.1
  comp η θ := η ≪≫ θ

attribute [local instance] homCategory

/-- An invertible 2-morphism of `B` between two equivalences, as an isomorphism of 1-morphisms
of the core of `B`. -/
def isoMk {a b : TwoCore B} {f g : a ⟶ b} (e : f.1 ≅ g.1) : f ≅ g where
  hom := e
  inv := e.symm
  hom_inv_id := e.self_symm_id
  inv_hom_id := e.symm_self_id

/-- The **core** of a bicategory `B`: the bicategory whose objects are all the objects of `B`,
whose 1-morphisms are those 1-morphisms of `B` that are equivalences in `B`, and whose
2-morphisms are the invertible 2-morphisms of `B` between such equivalences. The identities,
the compositions, the whiskerings, the associators and the unitors are those of `B`. The
objects form the copy `TwoCore B` of the type of objects of `B`, and a 2-morphism of the core
is given as an isomorphism, an invertible 2-morphism of `B` with its inverse. Here a
2-category is taken in the weak sense, as a bicategory.

See more: bdsv-modular-categories-bordism p.12
See more: bdsv-modular-categories-bordism p.12 -/
instance bicategory : Bicategory.{w, v} (TwoCore B) where
  toCategoryStruct := categoryStruct
  homCategory := homCategory
  whiskerLeft f _ _ η := whiskerLeftIso f.1 η
  whiskerRight η h := whiskerRightIso η h.1
  associator f g h := isoMk (α_ f.1 g.1 h.1)
  leftUnitor f := isoMk (λ_ f.1)
  rightUnitor f := isoMk (ρ_ f.1)
  whiskerLeft_id f g := Iso.ext (Bicategory.whiskerLeft_id f.1 g.1)
  whiskerLeft_comp f _ _ _ η θ := Iso.ext (Bicategory.whiskerLeft_comp f.1 (Iso.hom η) (Iso.hom θ))
  id_whiskerLeft η := Iso.ext (Bicategory.id_whiskerLeft (Iso.hom η))
  comp_whiskerLeft f g _ _ η := Iso.ext (Bicategory.comp_whiskerLeft f.1 g.1 (Iso.hom η))
  id_whiskerRight f g := Iso.ext (Bicategory.id_whiskerRight f.1 g.1)
  comp_whiskerRight η θ i := Iso.ext (Bicategory.comp_whiskerRight (Iso.hom η) (Iso.hom θ) i.1)
  whiskerRight_id η := Iso.ext (Bicategory.whiskerRight_id (Iso.hom η))
  whiskerRight_comp η g h := Iso.ext (Bicategory.whiskerRight_comp (Iso.hom η) g.1 h.1)
  whisker_assoc f _ _ η h := Iso.ext (Bicategory.whisker_assoc f.1 (Iso.hom η) h.1)
  whisker_exchange η θ := Iso.ext (Bicategory.whisker_exchange (Iso.hom η) (Iso.hom θ))
  pentagon f g h i := Iso.ext (Bicategory.pentagon f.1 g.1 h.1 i.1)
  triangle f g := Iso.ext (Bicategory.triangle f.1 g.1)

end TwoCore

end CategoryTheory.Bicategory
