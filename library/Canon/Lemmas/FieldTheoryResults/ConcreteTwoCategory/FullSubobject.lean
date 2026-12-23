/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subobjects in concrete 2-categories

A full subobject of an object of a concrete 2-category is a class of objects of the category with a
structure on the full subcategory, such that the morphisms with values in the class are those to the
subobject.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.FullSubobject`: full subobjects.
* `FieldTheoryResults.ConcreteTwoCategory.FullSubobject.incl`: the inclusion.
* `FieldTheoryResults.ConcreteTwoCategory.FullSubobject.factor`: morphisms into a full subobject.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory

open CategoryTheory

variable {K : ConcreteTwoCategory.{u, v}}

/-- A full subobject of `X`: a class of objects with a structure on the full subcategory, for which
morphisms to `X` with values in the class factor in one way through the inclusion. -/
structure FullSubobject (X : K.Obj) where
  /-- The class of objects. -/
  prop : ObjectProperty X.carrier
  /-- The structure. -/
  str : K.Str prop.FullSubcategory
  /-- The inclusion is a morphism. -/
  inclStr : K.MapStr str X.str prop.ι
  /-- Morphisms with values in the class factor. -/
  factorStr : ∀ {W : K.Obj} (f : W ⟶ X) (h : ∀ w, prop (Hom.obj f w)),
    K.MapStr W.str str (prop.lift f.toFunctor h)
  /-- The factorisation. -/
  factorStr_incl : ∀ {W : K.Obj} (f : W ⟶ X) (h : ∀ w, prop (Hom.obj f w)),
    K.compStr (factorStr f h) inclStr = f.str
  /-- Structures on functors are determined after the inclusion. -/
  mapStr_ext : ∀ {W : K.Obj} {J : W.carrier ⥤ prop.FullSubcategory} {j k : K.MapStr W.str str J},
    K.compStr j inclStr = K.compStr k inclStr → j = k
  /-- Natural transformations are 2-morphisms when they are so after the inclusion. -/
  twoCell_ext : ∀ {W : K.Obj} {J J' : W.carrier ⥤ prop.FullSubcategory} {j : K.MapStr W.str str J}
    {k : K.MapStr W.str str J'} {α : J ⟶ J'}, K.IsTwoCell (K.compStr j inclStr)
      (K.compStr k inclStr) (Functor.whiskerRight α prop.ι) → K.IsTwoCell j k α

namespace FullSubobject

variable {W X : K.Obj} (S : FullSubobject X)

/-- The full subobject as an object. -/
@[reducible]
def obj : K.Obj := ⟨S.prop.FullSubcategory, S.str⟩

/-- The inclusion. -/
def incl : S.obj ⟶ X := ⟨S.prop.ι, S.inclStr⟩

/-- A morphism with values in the class, as a morphism to the subobject. -/
def factor (f : W ⟶ X) (h : ∀ w, S.prop (Hom.obj f w)) : W ⟶ S.obj :=
  ⟨S.prop.lift f.toFunctor h, S.factorStr f h⟩

@[reassoc (attr := simp)]
theorem factor_incl (f : W ⟶ X) (h : ∀ w, S.prop (Hom.obj f w)) : S.factor f h ≫ S.incl = f :=
  congrArg (Hom.mk f.toFunctor) (S.factorStr_incl f h)

variable {S}

/-- The object of an identity of equal objects. -/
theorem eqToHom_hom {x y : S.prop.FullSubcategory} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h
  rfl

/-- Morphisms to a full subobject are determined by their composites with the inclusion. -/
theorem hom_ext {f g : W ⟶ S.obj} (h : f ≫ S.incl = g ≫ S.incl) : f = g := by
  have hobj : f.toFunctor = g.toFunctor := by
    refine CategoryTheory.Functor.ext (fun x => ObjectProperty.FullSubcategory.ext
      (Functor.congr_obj (congrArg Hom.toFunctor h) x)) fun x y φ => S.prop.hom_ext ?_
    refine (Functor.congr_hom (congrArg Hom.toFunctor h) φ).trans ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom, eqToHom_hom]
    rfl
  obtain ⟨J, a⟩ := f
  obtain ⟨J', b⟩ := g
  cases hobj
  exact congrArg (Hom.mk J) (S.mapStr_ext (by injection h))

/-- A family of isomorphisms is a 2-morphism when it is one after the inclusion. -/
theorem isTwoIso {f g : W ⟶ S.obj} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    {f' g' : W ⟶ X} (hf : f ≫ S.incl = f') (hg : g ≫ S.incl = g')
    {φ' : ∀ x, Hom.obj f' x ≅ Hom.obj g' x} (h : IsTwoIso f' g' φ')
    (hφ : ∀ x, HEq (φ' x) (S.prop.ι.mapIso (φ x))) : IsTwoIso f g φ := by
  subst hf hg
  obtain ⟨a, ha, e⟩ := h
  have h₁ (z) : (φ z).hom.hom = a.hom.app z :=
    congrArg Iso.hom ((eq_of_heq (hφ z)).symm.trans (e z).symm)
  let α : f.toFunctor ≅ g.toFunctor := NatIso.ofComponents φ fun {x y} m => S.prop.hom_ext (by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, h₁, h₁]
    exact a.hom.naturality m)
  have h₂ : Functor.whiskerRight α.hom S.prop.ι = a.hom := NatTrans.ext (funext h₁)
  exact ⟨α, S.twoCell_ext (h₂ ▸ ha), fun _ => rfl⟩

end FullSubobject

end FieldTheoryResults.ConcreteTwoCategory
