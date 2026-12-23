/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart
import Canon.StatementNotions.Dicategory.SymmetricMonoidal

/-!
# The homotopy category of a full part of a dicategory object

The homotopy category of a full part of a dicategory object has the same objects as that of the
dicategory object, and fewer morphisms: 1-cells of the part are equivalent in the part when they are
so in the dicategory object. For symmetric monoidal categories the inclusion is monoidal.

## Main definitions

* `FieldTheoryResults.Dicategory.FullPart.hoCatIncl`: the inclusion of homotopy categories, a faithful functor
  that is monoidal over symmetric monoidal categories.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults.ConcreteTwoCategory StatementNotions

namespace FieldTheoryResults.Dicategory.FullPart

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {P : FullPart C.toOperations}

section Cells

variable {a b c : P.dicategory.C₀.carrier}

/-- A 0-cell of the part, as a 0-cell. -/
def inclZero (a : P.dicategory.C₀.carrier) : C.C₀.carrier := a

/-- A 1-morphism of the part, as a 1-morphism. -/
def inclOne (D : HomBicategory P.dicategory a b) : HomBicategory C (inclZero a) (inclZero b) :=
  ⟨D.1.obj, D.2.1, D.2.2⟩

/-- A 2-morphism of the part, as a 2-morphism. -/
def inclTwo {D E : HomBicategory P.dicategory a b} (f : D ⟶ E) : inclOne D ⟶ inclOne E :=
  ⟨f.1.obj, congrArg (·.obj) f.2.1, congrArg (·.obj) f.2.2⟩

/-- A 2-morphism between 1-morphisms of the part. -/
def liftTwo {D E : HomBicategory P.dicategory a b} (f : inclOne D ⟶ inclOne E) : D ⟶ E :=
  ⟨⟨f.1, (P.two_iff _).2 ⟨cast (congrArg P.one.prop f.2.1.symm) D.1.property,
    cast (congrArg P.one.prop f.2.2.symm) E.1.property⟩⟩,
    ObjectProperty.FullSubcategory.ext f.2.1, ObjectProperty.FullSubcategory.ext f.2.2⟩

/-- 2-morphisms of the part are isomorphic when they are so in the dicategory object. -/
theorem nonempty_iso_iff {D E : HomBicategory P.dicategory a b} {f g : D ⟶ E} :
    Nonempty (inclTwo f ≅ inclTwo g) ↔ Nonempty (f ≅ g) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨⟨⟨e.hom.1⟩, isEqToHom_of_hom e.hom.2.1, isEqToHom_of_hom e.hom.2.2⟩,
      ⟨⟨e.inv.1⟩, isEqToHom_of_hom e.inv.2.1, isEqToHom_of_hom e.inv.2.2⟩,
      Subtype.ext (P.two.prop.hom_ext (congrArg Subtype.val e.hom_inv_id)),
      Subtype.ext (P.two.prop.hom_ext (congrArg Subtype.val e.inv_hom_id))⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨⟨e.hom.1.hom, e.hom.2.1.map P.one.prop.ι, e.hom.2.2.map P.one.prop.ι⟩,
      ⟨e.inv.1.hom, e.inv.2.1.map P.one.prop.ι, e.inv.2.2.map P.one.prop.ι⟩,
      Subtype.ext (congrArg (fun x => x.1.hom) e.hom_inv_id),
      Subtype.ext (congrArg (fun x => x.1.hom) e.inv_hom_id)⟩⟩

/-- 1-morphisms of the part are equivalent when they are so in the dicategory object. -/
theorem equivalent_inclOne {D E : HomBicategory P.dicategory a b} :
    Equivalent _ (inclOne D) (inclOne E) ↔ Equivalent _ D E := by
  constructor
  · rintro ⟨f, g, e, e'⟩
    exact ⟨liftTwo f, liftTwo g, nonempty_iso_iff.1 e, nonempty_iso_iff.1 e'⟩
  · rintro ⟨f, g, e, e'⟩
    exact ⟨inclTwo f, inclTwo g, nonempty_iso_iff.2 e, nonempty_iso_iff.2 e'⟩

end Cells

open HoCat HomotopyOneCategory

variable (P) in
/-- The homotopy category of the part, included in that of the dicategory object. -/
def hoCatIncl : HoCat P.dicategory ⥤ HoCat C where
  obj X := ⟨inclZero X.cell⟩
  map := Quot.map inclOne fun _ _ => equivalent_inclOne.2
  map_id _ := rfl
  map_comp := Quot.ind fun _ => Quot.ind fun _ => rfl

/-- 1-morphisms of the part have one class when they have one in the dicategory object. -/
instance : (hoCatIncl P).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    exact Quot.sound
      (equivalent_inclOne.1 (nonempty_iso_iff_equivalent.1 (oneClass_eq_iff.1 h)))

/-- An isomorphism of 1-cells of the part, as an isomorphism of 1-cells. -/
theorem hasSquare_incl {a a' b b' : P.dicategory.C₀.carrier} {φ : a ⟶ a'} {ψ : b ⟶ b'}
    {D E : P.dicategory.C₁.carrier} (h : HomBicategory.HasSquare P.dicategory φ ψ D E) :
    HomBicategory.HasSquare C (a := inclZero a) (a' := inclZero a') (b := inclZero b)
      (b' := inclZero b') φ ψ D.obj E.obj := by
  obtain ⟨e, hs, ht⟩ := h
  exact ⟨P.one.prop.ι.mapIso e, hs, ht⟩

/-- The 1-morphism of an isomorphism of 0-cells is in the part up to equivalence. -/
theorem oneClass_inclOne_companionOne {a b : P.dicategory.C₀.carrier} (φ : a ⟶ b) :
    oneClass (inclOne (HomBicategory.companionOne φ)) = oneClass
      (HomBicategory.companionOne (C := C) (a := inclZero a) (b := inclZero b) φ) := by
  let ψ : inclZero a ≅ inclZero b := @asIso _ _ _ _ φ (C.isIso₀ _)
  exact oneClass_eq_of_hasSquare (((IsomorphicOver.symm (φ := Iso.refl (inclZero a)) (ψ := ψ)
    (hasSquare_incl (HomBicategory.hasSquare_companionOne φ))).trans
      (HomBicategory.hasSquare_companionOne ψ.hom)).congr (isEqUpTo_of_eq (Category.comp_id _))
        (isEqUpTo_of_eq ψ.inv_hom_id))

section Monoidal

open MonoidalCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {P : FullPart C.toOperations}

/-- The comparison of tensor products of a composite, undone by those of its factors. -/
theorem tensorator_comp_inv {X Y Z : smc.{u, v}.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X.carrier) :
    (Smc.tensorator (f ≫ g) x y).hom ≫ g.toFunctor.map (Smc.tensorator f x y).inv ≫
      (Smc.tensorator g (f.toFunctor.obj x) (f.toFunctor.obj y)).inv =
        𝟙 (g.toFunctor.obj (f.toFunctor.obj x) ⊗ g.toFunctor.obj (f.toFunctor.obj y)) := by
  refine (congrArg (· ≫ _) (rfl : _ = (Smc.tensorator g (f.toFunctor.obj x)
    (f.toFunctor.obj y)).hom ≫ g.toFunctor.map (Smc.tensorator f x y).hom)).trans ?_
  rw [Category.assoc, ← g.toFunctor.map_comp_assoc]
  simp

/-- Tensor products of 1-morphisms are those of the dicategory object up to equivalence. -/
theorem oneClass_inclOne_tensorOne {a a' b b' : P.dicategory.C₀.carrier}
    (D : HomBicategory P.dicategory a a') (E : HomBicategory P.dicategory b b') :
    oneClass (inclOne (HomBicategory.tensorOne D E)) =
      oneClass (HomBicategory.tensorOne (inclOne D) (inclOne E)) := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  have h := HomBicategory.tensorOne_hasSquare (C := C) ⟨P.one.incl.toFunctor.obj D, rfl, rfl⟩
    ⟨P.one.incl.toFunctor.obj E, rfl, rfl⟩
  exact oneClass_eq_of_hasSquare (((hasSquare_incl (HomBicategory.hasSquare_tensorOne _ _)).trans
    ((IsomorphicOver.of_iso (Smc.tensorator P.one.incl D E).symm).trans h)).congr
        (isEqUpTo_of_eq (tensorator_comp_inv P.one.incl C.s₀ D E))
        (isEqUpTo_of_eq (tensorator_comp_inv P.one.incl C.t₀ D E)))

/-- The inclusion keeps tensor products with a 0-cell on the right. -/
theorem map_whiskerRight {X Y : HoCat P.dicategory} (f : X ⟶ Y) (Z : HoCat P.dicategory) :
    (hoCatIncl P).map (f ▷ Z) = (hoCatIncl P).map f ▷ (hoCatIncl P).obj Z := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  exact oneClass_inclOne_tensorOne f (HomBicategory.idOne P.dicategory Z.cell)

/-- The inclusion keeps tensor products with a 0-cell on the left. -/
theorem map_whiskerLeft (Z : HoCat P.dicategory) {X Y : HoCat P.dicategory} (f : X ⟶ Y) :
    (hoCatIncl P).map (Z ◁ f) = (hoCatIncl P).obj Z ◁ (hoCatIncl P).map f := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  exact oneClass_inclOne_tensorOne (HomBicategory.idOne P.dicategory Z.cell) f

/-- The inclusion is monoidal. -/
instance : (hoCatIncl P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => (Category.comp_id _).trans
        ((map_whiskerRight f Z).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun Z f => (Category.comp_id _).trans
        ((map_whiskerLeft Z f).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z =>
        (congrArg₂ (· ≫ ·) (id_whiskerRight ((hoCatIncl P).obj X ⊗ (hoCatIncl P).obj Y)
          ((hoCatIncl P).obj Z)) (Category.id_comp _)).trans <| (Category.id_comp _).trans <|
        (oneClass_inclOne_companionOne _).trans <| (Category.comp_id _).symm.trans <|
        congrArg ((α_ ((hoCatIncl P).obj X) ((hoCatIncl P).obj Y) ((hoCatIncl P).obj Z)).hom ≫ ·)
          ((Category.comp_id _).trans (whiskerLeft_id ((hoCatIncl P).obj X)
            ((hoCatIncl P).obj Y ⊗ (hoCatIncl P).obj Z))).symm
      left_unitality := fun X => (oneClass_inclOne_companionOne _).symm.trans <|
        (Category.id_comp _).symm.trans <| congrArg₂ (· ≫ ·)
          (id_whiskerRight (𝟙_ (HoCat C)) ((hoCatIncl P).obj X)).symm (Category.id_comp _).symm
      right_unitality := fun X => (oneClass_inclOne_companionOne _).symm.trans <|
        (Category.id_comp _).symm.trans <| congrArg₂ (· ≫ ·)
          (whiskerLeft_id ((hoCatIncl P).obj X) (𝟙_ (HoCat C))).symm (Category.id_comp _).symm }

end Monoidal

end FieldTheoryResults.Dicategory.FullPart
