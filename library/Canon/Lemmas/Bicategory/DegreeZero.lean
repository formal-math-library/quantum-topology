/-
The bicategory of the 2-morphisms of degree zero of a graded bicategory.
-/
import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The part of degree zero of a graded bicategory

Let `B` be a bicategory with a grading `G`.  The bicategory `DegreeZero G` has the objects and
the 1-morphisms of `B`, and its 2-morphisms are the 2-morphisms of `B` that are homogeneous of
degree zero: those that preserve the degree.  Identities, both compositions and the
associativity and unit constraints are those of `B`.  It is the sub-bicategory of `B` with
all objects, all 1-morphisms and the 2-morphisms of degree zero.

* `DegreeZero G`, `DegreeZero.Hom`, `DegreeZero.homCategory`, `DegreeZero.bicategory`.
* `DegreeZero.inclusion`: the inclusion into `B`, a strict pseudofunctor that is injective on
  2-morphisms (`DegreeZero.inclusion_map₂_injective`) and whose image is the part of degree
  zero (`DegreeZero.exists_inclusion_map₂_eq_iff`).

The grading is an explicit argument of `DegreeZero`: a bicategory may carry several.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

/-- The objects of the part of degree zero of a bicategory `B` with a grading `G`: a copy of
the type of objects of `B`, which carries the bicategory `DegreeZero.bicategory`. -/
def DegreeZero {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    (_G : Grading B) : Type u :=
  B

namespace DegreeZero

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {G : Grading B}

/-- The object of `B` that an object of the part of degree zero stands for. -/
def as (a : DegreeZero G) : B :=
  a

/-- The 1-morphisms of the part of degree zero from `a` to `b`: a copy of the type of
1-morphisms of `B`, which carries the category of the 2-morphisms of degree zero. -/
def Hom (a b : DegreeZero G) : Type v :=
  a.as ⟶ b.as

namespace Hom

variable {a b : DegreeZero G}

/-- A 1-morphism of `B` as a 1-morphism of the part of degree zero. -/
abbrev mk (f : a.as ⟶ b.as) : Hom a b :=
  f

/-- The 1-morphism of `B` that a 1-morphism of the part of degree zero stands for. -/
abbrev hom (f : Hom a b) : a.as ⟶ b.as :=
  f

end Hom

/-- The category of 1-morphisms from `a` to `b` of the part of degree zero.  A morphism from
`f` to `g` is a 2-morphism `f ⟶ g` of `B` that is homogeneous of degree zero; identities and
composition are those of `B`. -/
instance homCategory (a b : DegreeZero G) : Category (Hom a b) where
  Hom f g := G.deg f.hom g.hom 0
  id f := ⟨𝟙 f.hom, G.id_mem f.hom⟩
  comp η θ := ⟨η.1 ≫ θ.1, (letI := G; Grading.mem_of_eq (add_zero 0) (G.comp_mem η.2 θ.2))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

variable (G)

/-- The part of degree zero of a bicategory `B` with a grading `G`: the bicategory with the
objects and the 1-morphisms of `B` whose 2-morphisms are the 2-morphisms of `B` of degree
zero.  The identity 1-morphisms, the composition of 1-morphisms, whiskering, vertical
composition and the associativity and unit constraints are those of `B`. -/
instance bicategory : Bicategory (DegreeZero G) where
  Hom := Hom
  id a := Hom.mk (𝟙 a.as)
  comp f g := Hom.mk (f.hom ≫ g.hom)
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨f.hom ◁ η.1, G.whiskerLeft_mem f.hom η.2⟩
  whiskerRight η h := ⟨η.1 ▷ h.hom, G.whiskerRight_mem h.hom η.2⟩
  associator f g h :=
    { hom := ⟨(α_ f.hom g.hom h.hom).hom, G.associator_hom_mem ..⟩
      inv := ⟨(α_ f.hom g.hom h.hom).inv, (letI := G; Grading.associator_inv_mem ..)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  leftUnitor f :=
    { hom := ⟨(λ_ f.hom).hom, G.leftUnitor_hom_mem _⟩
      inv := ⟨(λ_ f.hom).inv, (letI := G; Grading.leftUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  rightUnitor f :=
    { hom := ⟨(ρ_ f.hom).hom, G.rightUnitor_hom_mem _⟩
      inv := ⟨(ρ_ f.hom).inv, (letI := G; Grading.rightUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  whiskerLeft_id _ _ := Subtype.ext (whiskerLeft_id ..)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (whiskerLeft_comp ..)
  id_whiskerLeft _ := Subtype.ext (id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Subtype.ext (comp_whiskerLeft ..)
  id_whiskerRight _ _ := Subtype.ext (id_whiskerRight ..)
  comp_whiskerRight _ _ _ := Subtype.ext (comp_whiskerRight ..)
  whiskerRight_id _ := Subtype.ext (whiskerRight_id _)
  whiskerRight_comp _ _ _ := Subtype.ext (whiskerRight_comp ..)
  whisker_assoc _ _ _ _ _ := Subtype.ext (whisker_assoc ..)
  whisker_exchange _ _ := Subtype.ext (whisker_exchange ..)
  pentagon _ _ _ _ := Subtype.ext (pentagon ..)
  triangle _ _ := Subtype.ext (triangle ..)

/-- The 2-morphisms of degree zero between two 1-morphisms form an additive group: a
homogeneous part of a group of 2-morphisms of `B`. -/
instance instAddCommGroupHom₂ {a b : DegreeZero G} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  AddSubgroup.toAddCommGroup _

/-- The categories of 1-morphisms of the part of degree zero are preadditive. -/
instance instPreadditiveHom (a b : DegreeZero G) : Preadditive (a ⟶ b) where
  homGroup f g := instAddCommGroupHom₂ G f g
  add_comp _ _ _ η η' θ := Subtype.ext (Preadditive.add_comp _ _ _ η.1 η'.1 θ.1)
  comp_add _ _ _ η θ θ' := Subtype.ext (Preadditive.comp_add _ _ _ η.1 θ.1 θ'.1)

/-- Horizontal composition in the part of degree zero is additive in each variable. -/
instance instLocallyPreadditive : LocallyPreadditive (DegreeZero G) where
  whiskerLeft_add f _ _ η θ := Subtype.ext (G.whiskerLeft_add f.hom η.1 θ.1)
  add_whiskerRight η θ h := Subtype.ext (G.add_whiskerRight η.1 θ.1 h.hom)

/-- The inclusion of the part of degree zero into `B`: it does nothing on objects and on
1-morphisms, and takes a 2-morphism of degree zero to itself. -/
def inclusion : StrictPseudofunctor (DegreeZero G) B where
  obj a := a.as
  map f := f.hom
  map₂ η := η.1
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {a b c} f g g' η := by
    show f.hom ◁ η.1 = 𝟙 (f.hom ≫ g.hom) ≫ f.hom ◁ η.1 ≫ 𝟙 (f.hom ≫ g'.hom)
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right {a b c f f'} η g := by
    show η.1 ▷ g.hom = 𝟙 (f.hom ≫ g.hom) ≫ η.1 ▷ g.hom ≫ 𝟙 (f'.hom ≫ g.hom)
    rw [Category.id_comp, Category.comp_id]
  map₂_associator {a b c d} f g h := by
    show (α_ f.hom g.hom h.hom).hom = 𝟙 ((f.hom ≫ g.hom) ≫ h.hom) ≫
      𝟙 (f.hom ≫ g.hom) ▷ h.hom ≫ (α_ f.hom g.hom h.hom).hom ≫
        f.hom ◁ 𝟙 (g.hom ≫ h.hom) ≫ 𝟙 (f.hom ≫ g.hom ≫ h.hom)
    simp
  map₂_left_unitor {a b} f := by
    show (λ_ f.hom).hom = 𝟙 (𝟙 a.as ≫ f.hom) ≫ 𝟙 (𝟙 a.as) ▷ f.hom ≫ (λ_ f.hom).hom
    simp
  map₂_right_unitor {a b} f := by
    show (ρ_ f.hom).hom = 𝟙 (f.hom ≫ 𝟙 b.as) ≫ f.hom ◁ 𝟙 (𝟙 b.as) ≫ (ρ_ f.hom).hom
    simp
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

variable {G}

/-- The inclusion of the part of degree zero is injective on 2-morphisms. -/
theorem inclusion_map₂_injective {a b : DegreeZero G} (f g : a ⟶ b) :
    Function.Injective fun η : f ⟶ g => (inclusion G).map₂ η :=
  fun _ _ h => Subtype.ext h

/-- A 2-morphism of `B` between two 1-morphisms of the part of degree zero has degree zero
exactly when it is a 2-morphism of the part of degree zero. -/
theorem exists_inclusion_map₂_eq_iff {a b : DegreeZero G} (f g : a ⟶ b)
    (θ : (inclusion G).map f ⟶ (inclusion G).map g) :
    (∃ η : f ⟶ g, (inclusion G).map₂ η = θ) ↔
      θ ∈ G.deg ((inclusion G).map f) ((inclusion G).map g) 0 :=
  ⟨fun ⟨η, h⟩ => h ▸ η.2, fun h => ⟨⟨θ, h⟩, rfl⟩⟩

end DegreeZero

end CategoryTheory.Bicategory
