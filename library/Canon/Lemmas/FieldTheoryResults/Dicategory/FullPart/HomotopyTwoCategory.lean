/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.Dicategory.AmbidextrousCells
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.HoCat

/-!
# Adjoint 1-cells of a full part of a dicategory object

A full part of a dicategory object has all 2-cells and 3-cells between its 1-cells. So it has the
same adjunctions: 1-cells of the part are adjoint in the part, with unit and counit that have one
adjoint on both sides, when they are so in the dicategory object.

## Main definitions

* `FieldTheoryResults.Dicategory.FullPart.inclBicategory`: the 1-cells, 2-cells and 3-cells of the part
  between two 0-cells, in the bicategory of those of the dicategory object.
* `FieldTheoryResults.Dicategory.FullPart.inclHomotopy`: the homotopy 2-category of the part, in that of the
  dicategory object.

## Main results

* `FieldTheoryResults.Dicategory.FullPart.areAdjoint_of_incl`: adjoint classes of 1-cells.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults.ConcreteTwoCategory StatementNotions

namespace FieldTheoryResults.Dicategory.FullPart

open HomotopyOneCategory HomotopyTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {P : FullPart C.toOperations}

section HomBicategory

open TwoCell BraidedDualizability.ThreeCells

variable {a b : P.dicategory.C₀.carrier} {D E F G : HomBicategory P.dicategory a b}

/-- A 3-cell of the part, as a 3-cell. -/
def inclThree {f g : D ⟶ E} (w : f ⟶ g) : inclTwo f ⟶ inclTwo g :=
  ⟨w.1.hom, w.2.1.map P.one.prop.ι, w.2.2.map P.one.prop.ι⟩

/-- A 3-cell between 2-cells of the part. -/
def liftThree {f g : D ⟶ E} (w : inclTwo f ⟶ inclTwo g) : f ⟶ g :=
  ⟨⟨w.1⟩, isEqToHom_of_hom w.2.1, isEqToHom_of_hom w.2.2⟩

/-- The associators are those of the dicategory object. -/
theorem inclThree_associator (f : D ⟶ E) (g : E ⟶ F) (h : F ⟶ G) :
    inclThree (α_ f g h).hom = (α_ (inclTwo f) (inclTwo g) (inclTwo h)).hom :=
  TwoCell.hom_ext (((isEqUpTo_vassoc (h := f) (k := g) (l := h) (e := f.2.2.trans g.2.1.symm)
    (e' := g.2.2.trans h.2.1.symm) rfl rfl rfl).map P.two.prop.ι).trans
      (isEqUpTo_vassoc (h := inclTwo f) (k := inclTwo g) (l := inclTwo h) rfl rfl rfl).symm)

/-- The left unitors are those of the dicategory object. -/
theorem inclThree_leftUnitor (f : D ⟶ E) : inclThree (λ_ f).hom = (λ_ (inclTwo f)).hom :=
  TwoCell.hom_ext (((isEqUpTo_topId f).map P.two.prop.ι).trans (isEqUpTo_topId (inclTwo f)).symm)

/-- The right unitors are those of the dicategory object. -/
theorem inclThree_rightUnitor (f : D ⟶ E) : inclThree (ρ_ f).hom = (ρ_ (inclTwo f)).hom :=
  TwoCell.hom_ext (((isEqUpTo_bottomId f).map P.two.prop.ι).trans
    (isEqUpTo_bottomId (inclTwo f)).symm)

variable (a b) in
/-- The 1-cells, 2-cells and 3-cells of the part between two 0-cells, in the bicategory of those of
the dicategory object. -/
def inclBicategory : StrictPseudofunctor (HomBicategory P.dicategory a b)
    (HomBicategory C (inclZero a) (inclZero b)) :=
  .mk'
  { obj := inclOne
    map := inclTwo
    map₂ := inclThree
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_associator := fun f g h => (inclThree_associator f g h).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_left_unitor := fun f => (inclThree_leftUnitor f).trans (Category.id_comp _).symm
    map₂_right_unitor := fun f => (inclThree_rightUnitor f).trans (Category.id_comp _).symm }

instance : ((inclBicategory a b).toPseudofunctor.mapFunctor D E).Full where
  map_surjective {f g} w := ⟨liftThree (f := f) (g := g) w, rfl⟩

instance : ((inclBicategory a b).toPseudofunctor.mapFunctor D E).Faithful where
  map_injective {f g _ _} h := congrArg (liftThree (f := f) (g := g)) h

/-- A 2-cell between 1-cells of the part has one adjoint on both sides in the part when it has one
in the dicategory object. -/
theorem ambidextrous_of_incl {f : D ⟶ E} (h : ambidextrous _ (homMk (inclTwo f))) :
    ambidextrous _ (homMk f) := by
  obtain ⟨w, v, ⟨s⟩, ⟨t⟩, h⟩ := h
  obtain ⟨i⟩ : Nonempty (w ≅ inclTwo f) := homMk_eq_iff.1 h
  obtain ⟨s⟩ := nonempty_adjunction_of_iso_left s i
  obtain ⟨t⟩ := nonempty_adjunction_of_iso_right t i
  obtain ⟨s, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map
    (inclBicategory a b).toPseudofunctor (f := f) (g := liftTwo v) s
  obtain ⟨t, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map
    (inclBicategory a b).toPseudofunctor (f := liftTwo v) (g := f) t
  exact ⟨f, liftTwo v, ⟨s⟩, ⟨t⟩, rfl⟩

end HomBicategory

section HomotopyTwoCategory

open CellClasses

/-- An isomorphism that joins 2-cells of the part joins them as 2-cells. -/
theorem joins_incl {D E D' E' : P.dicategory.C₁.carrier} {φ : D ⟶ D'} {ψ : E ⟶ E'}
    {h h' : P.dicategory.C₂.carrier} (w : Joins P.dicategory.toCells φ ψ h h') :
    Joins C.toCells φ.hom ψ.hom h.obj h'.obj := by
  obtain ⟨p, hs, ht⟩ := w
  exact ⟨P.two.prop.ι.mapIso p, hs.map P.one.prop.ι, ht.map P.one.prop.ι⟩

/-- An object of the homotopy 2-category of the part, in that of the dicategory object. -/
def inclObject (X : HomotopyTwoCategory P.dicategory) : HomotopyTwoCategory C := ⟨inclZero X.cell⟩

variable {X Y Z W : HomotopyTwoCategory P.dicategory}

/-- A 1-cell of the part, as a 1-morphism of the homotopy 2-category of the dicategory object. -/
def inclHom (f : X ⟶ Y) : inclObject X ⟶ inclObject Y := ⟨inclOne f.as⟩

/-- The class of a 2-cell of the part, as a class of 2-cells of the dicategory object. -/
def inclClass {f g : X ⟶ Y} : (f ⟶ g) → (inclHom f ⟶ inclHom g) :=
  Quotient.map inclTwo fun _ _ => nonempty_iso_iff.2

/-- Composition with a 1-cell on the left. -/
theorem inclClass_whiskerLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    inclClass (f ◁ η) = inclHom f ◁ inclClass η := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  rfl

/-- Composition with a 1-cell on the right. -/
theorem inclClass_whiskerRight {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    inclClass (η ▷ h) = inclClass η ▷ inclHom h := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  rfl

/-- The associators are those of the dicategory object. -/
theorem inclClass_associator (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    inclClass (α_ f g h).hom = (α_ (inclHom f) (inclHom g) (inclHom h)).hom := by
  have h₁ := joins_incl (HomBicategory.isCompanion_companion (C := P.dicategory)
    (D := ((f ≫ g) ≫ h).as) (E := (f ≫ g ≫ h).as) (P.dicategory.hassoc f.as.1 g.as.1 h.as.1
      (HomBicategory.composable ..) (HomBicategory.composable ..)) (P.dicategory.hassoc_source ..)
    (P.dicategory.hassoc_target ..))
  have h₂ := HomBicategory.isCompanion_companion (C := C)
    (D := ((inclHom f ≫ inclHom g) ≫ inclHom h).as) (E := (inclHom f ≫ inclHom g ≫ inclHom h).as)
    (C.hassoc f.as.1.obj g.as.1.obj h.as.1.obj
      (HomBicategory.composable (inclHom f).as (inclHom g).as)
      (HomBicategory.composable (inclHom g).as (inclHom h).as)) (C.hassoc_source ..)
    (C.hassoc_target ..)
  exact HomBicategory.homMk_eq_of_sameClass (IsCompanion.sameClass h₁ h₂ (isEqUpTo_refl _))

variable (P) in
/-- The homotopy 2-category of the part, in that of the dicategory object. -/
def inclHomotopy : StrictPseudofunctor (HomotopyTwoCategory P.dicategory) (HomotopyTwoCategory C) :=
  .mk'
  { obj := inclObject
    map := inclHom
    map₂ := inclClass
    map₂_id := fun _ => rfl
    map₂_comp := Quotient.ind fun _ => Quotient.ind fun _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := fun f _ _ η => (inclClass_whiskerLeft f η).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right := fun η h => (inclClass_whiskerRight η h).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_associator := fun f g h => (inclClass_associator f g h).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_left_unitor := fun _ => (Category.id_comp _).symm
    map₂_right_unitor := fun _ => (Category.id_comp _).symm }

instance : ((inclHomotopy P).toPseudofunctor.mapFunctor X Y).Full where
  map_surjective {f g} η := by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep η
    exact ⟨homMk (liftTwo (D := f.as) (E := g.as) w), rfl⟩

instance : ((inclHomotopy P).toPseudofunctor.mapFunctor X Y).Faithful where
  map_injective {f g η θ} h := by
    obtain ⟨η, rfl⟩ := Quotient.exists_rep η
    obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
    exact homMk_eq_iff.2 (nonempty_iso_iff.1 (homMk_eq_iff.1 h))

/-- **1-cells of a full part are adjoint in the part**, with unit and counit that have one adjoint
on both sides, when they are so in the dicategory object. -/
theorem areAdjoint_of_incl {f : X ⟶ Y} {g : Y ⟶ X}
    (h : AreAdjoint (homMk (inclHom f)) (homMk (inclHom g))) : AreAdjoint (homMk f) (homMk g) := by
  obtain ⟨adj, hu, hv⟩ := h.exists_adjunction
  obtain ⟨adj', hη, hε⟩ := CobordismGeneral.Values.exists_adjunction_of_map
    (inclHomotopy P).toPseudofunctor (f := f) (g := g) adj
  have key {X Y : HomotopyTwoCategory P.dicategory} {f g : X ⟶ Y} {η : f ⟶ g}
      (h : IsAmbidextrous ((inclHomotopy P).map₂ η)) : IsAmbidextrous η := by
    obtain ⟨η, rfl⟩ := Quotient.exists_rep η
    exact ambidextrous_of_incl h
  refine ⟨f, g, adj', ⟨key ?_, key ?_⟩, rfl, rfl⟩
  · exact hη ▸ .comp (.of_isIso _) (.comp hu (.of_isIso _))
  · exact hε ▸ .comp (.of_isIso _) (.comp hv (.of_isIso _))

end HomotopyTwoCategory

end FieldTheoryResults.Dicategory.FullPart
