/-
Bicategories transported along fully faithful functors on their hom categories.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Transported bicategories

Let `B` be a bicategory. A type `I` of indices with an object of `B` for each, categories of
1-morphisms with fully faithful functors to the hom categories of `B`, and chosen identities and
composites with comparisons in `B`, carry a bicategory structure: everything on 2-morphisms is
the preimage of the structure of `B`. Adjunctions correspond in both directions.

* `BraidedDualizability.TransportData`, `TransportData.Index`
* `BraidedDualizability.TransportData.mapAdjunction`, `liftAdjunction`
-/

namespace BraidedDualizability

open CategoryTheory Bicategory

universe w v u w₁ v₁ u₁

/-- Indices, categories of 1-morphisms and their comparison with a bicategory `B`, from which
the structure of `B` is transported. -/
structure TransportData (B : Type u) [Bicategory.{w, v} B] (I : Type u₁) where
  /-- The object of an index. -/
  obj : I → B
  /-- The 1-morphisms between two indices. -/
  Hom : I → I → Type v₁
  /-- The 2-morphisms. -/
  category : ∀ i j, Category.{w₁} (Hom i j)
  /-- The comparison with the hom category of `B`. -/
  toHom : ∀ i j, Hom i j ⥤ (obj i ⟶ obj j)
  /-- The comparison is full. -/
  full : ∀ i j, (toHom i j).Full
  /-- The comparison is faithful. -/
  faithful : ∀ i j, (toHom i j).Faithful
  /-- The identity of an index. -/
  id : ∀ i, Hom i i
  /-- It goes to the identity. -/
  idIso : ∀ i, (toHom i i).obj (id i) ≅ 𝟙 (obj i)
  /-- The composite of two 1-morphisms. -/
  comp : ∀ {i j l}, Hom i j → Hom j l → Hom i l
  /-- It goes to the composite. -/
  compIso : ∀ {i j l} (f : Hom i j) (g : Hom j l),
    (toHom i l).obj (comp f g) ≅ (toHom i j).obj f ≫ (toHom j l).obj g

namespace TransportData

variable {B : Type u} [Bicategory.{w, v} B] {I : Type u₁} (D : TransportData.{w, v, u, w₁, v₁, u₁} B I)

attribute [local instance] TransportData.category TransportData.full TransportData.faithful

/-- The objects of the transported bicategory. -/
structure Index (D : TransportData.{w, v, u, w₁, v₁, u₁} B I) : Type u₁ where
  /-- The index. -/
  val : I

noncomputable instance : CategoryStruct.{v₁} D.Index where
  Hom a b := D.Hom a.val b.val
  id a := D.id a.val
  comp f g := D.comp f g

instance (a b : D.Index) : Category.{w₁} (a ⟶ b) :=
  inferInstanceAs (Category.{w₁} (D.Hom a.val b.val))

/-- The comparison functor between two objects. -/
def map (a b : D.Index) : (a ⟶ b) ⥤ (D.obj a.val ⟶ D.obj b.val) :=
  D.toHom a.val b.val

instance (a b : D.Index) : (D.map a b).Full := D.full a.val b.val

instance (a b : D.Index) : (D.map a b).Faithful := D.faithful a.val b.val

/-- The comparison of identities. -/
def mapId (a : D.Index) : (D.map a a).obj (𝟙 a) ≅ 𝟙 (D.obj a.val) :=
  D.idIso a.val

/-- The comparison of composites. -/
def mapComp {a b c : D.Index} (f : a ⟶ b) (g : b ⟶ c) :
    (D.map a c).obj (f ≫ g) ≅ (D.map a b).obj f ≫ (D.map b c).obj g :=
  D.compIso f g

section Structure

variable {a b c d : D.Index}

/-- The associator of the transported bicategory. -/
noncomputable def associatorIso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h ≅ f ≫ g ≫ h :=
  (D.map a d).preimageIso (D.mapComp (f ≫ g) h ≪≫ whiskerRightIso (D.mapComp f g) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (D.mapComp g h).symm ≪≫ (D.mapComp f (g ≫ h)).symm)

/-- The left unitor of the transported bicategory. -/
noncomputable def leftUnitorIso (f : a ⟶ b) : 𝟙 a ≫ f ≅ f :=
  (D.map a b).preimageIso (D.mapComp (𝟙 a) f ≪≫ whiskerRightIso (D.mapId a) _ ≪≫ λ_ _)

/-- The right unitor of the transported bicategory. -/
noncomputable def rightUnitorIso (f : a ⟶ b) : f ≫ 𝟙 b ≅ f :=
  (D.map a b).preimageIso (D.mapComp f (𝟙 b) ≪≫ whiskerLeftIso _ (D.mapId b) ≪≫ ρ_ _)

/-- Whiskering on the left in the transported bicategory. -/
noncomputable def whiskerLeftCell (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') : f ≫ g ⟶ f ≫ g' :=
  (D.map a c).preimage
    ((D.mapComp f g).hom ≫ (D.map a b).obj f ◁ (D.map b c).map η ≫ (D.mapComp f g').inv)

/-- Whiskering on the right in the transported bicategory. -/
noncomputable def whiskerRightCell {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) : f ≫ g ⟶ f' ≫ g :=
  (D.map a c).preimage
    ((D.mapComp f g).hom ≫ (D.map a b).map η ▷ (D.map b c).obj g ≫ (D.mapComp f' g).inv)

@[simp]
theorem map_whiskerLeftCell (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (D.map a c).map (D.whiskerLeftCell f η) =
      (D.mapComp f g).hom ≫ (D.map a b).obj f ◁ (D.map b c).map η ≫ (D.mapComp f g').inv :=
  Functor.map_preimage _ _

@[simp]
theorem map_whiskerRightCell {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (D.map a c).map (D.whiskerRightCell η g) =
      (D.mapComp f g).hom ≫ (D.map a b).map η ▷ (D.map b c).obj g ≫ (D.mapComp f' g).inv :=
  Functor.map_preimage _ _

end Structure

noncomputable instance : Bicategory.{w₁, v₁} D.Index where
  homCategory a b := inferInstance
  whiskerLeft f _ _ η := D.whiskerLeftCell f η
  whiskerRight η g := D.whiskerRightCell η g
  associator f g h := D.associatorIso f g h
  leftUnitor f := D.leftUnitorIso f
  rightUnitor f := D.rightUnitorIso f
  whiskerLeft_id f g := (D.map _ _).map_injective (by simp)
  whiskerLeft_comp f _ _ _ η θ := (D.map _ _).map_injective (by simp)
  id_whiskerLeft {a b f g} η := (D.map _ _).map_injective (by
    simp only [map_whiskerLeftCell, Functor.map_comp, leftUnitorIso, Functor.preimageIso_hom,
      Functor.preimageIso_inv, Functor.map_preimage, Iso.trans_hom, Iso.trans_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Iso.cancel_iso_hom_left]
    rw [← Category.assoc (λ_ _).hom, ← leftUnitor_naturality, Category.assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp])
  comp_whiskerLeft f g _ _ η := (D.map _ _).map_injective (by
    simp only [map_whiskerLeftCell, Functor.map_comp, associatorIso, Functor.preimageIso_hom,
      Functor.preimageIso_inv, Functor.map_preimage, Iso.trans_hom, Iso.trans_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.cancel_iso_hom_left, whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
    rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp])
  id_whiskerRight f g := (D.map _ _).map_injective (by simp)
  comp_whiskerRight η θ g := (D.map _ _).map_injective (by simp)
  whiskerRight_id η := (D.map _ _).map_injective (by
    simp only [map_whiskerRightCell, Functor.map_comp, rightUnitorIso, Functor.preimageIso_hom,
      Functor.preimageIso_inv, Functor.map_preimage, Iso.trans_hom, Iso.trans_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, Iso.cancel_iso_hom_left]
    rw [← whiskerRight_id_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp])
  whiskerRight_comp η g h := (D.map _ _).map_injective (by
    simp only [map_whiskerRightCell, Functor.map_comp, associatorIso, Functor.preimageIso_hom,
      Functor.preimageIso_inv, Functor.map_preimage, Iso.trans_hom, Iso.trans_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.cancel_iso_hom_left, comp_whiskerRight, inv_hom_whiskerRight_assoc]
    rw [← whiskerRight_comp_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp])
  whisker_assoc f _ _ η h := (D.map _ _).map_injective (by simp [associatorIso])
  whisker_exchange η θ := (D.map _ _).map_injective (by simp [whisker_exchange_assoc])
  pentagon f g h i := (D.map _ _).map_injective (by
    simp [associatorIso, whisker_exchange_assoc])
  triangle f g := (D.map _ _).map_injective (by
    simp [associatorIso, leftUnitorIso, rightUnitorIso])

variable {a b c : D.Index}

/-- Whiskering on the left, in `B`. -/
theorem map_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (D.map a c).map (f ◁ η) =
      (D.mapComp f g).hom ≫ (D.map a b).obj f ◁ (D.map b c).map η ≫ (D.mapComp f g').inv :=
  D.map_whiskerLeftCell f η

/-- Whiskering on the right, in `B`. -/
theorem map_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (D.map a c).map (η ▷ g) =
      (D.mapComp f g).hom ≫ (D.map a b).map η ▷ (D.map b c).obj g ≫ (D.mapComp f' g).inv :=
  D.map_whiskerRightCell η g

/-- The associator, in `B`. -/
theorem map_associator_hom {d : D.Index} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.map a d).map (α_ f g h).hom = (D.mapComp (f ≫ g) h).hom ≫
      (D.mapComp f g).hom ▷ (D.map c d).obj h ≫ (α_ _ _ _).hom ≫
        (D.map a b).obj f ◁ (D.mapComp g h).inv ≫ (D.mapComp f (g ≫ h)).inv := by
  show (D.map a d).map (D.associatorIso f g h).hom = _
  simp [associatorIso]

/-- The inverse associator, in `B`. -/
theorem map_associator_inv {d : D.Index} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.map a d).map (α_ f g h).inv = (D.mapComp f (g ≫ h)).hom ≫
      (D.map a b).obj f ◁ (D.mapComp g h).hom ≫ (α_ _ _ _).inv ≫
        (D.mapComp f g).inv ▷ (D.map c d).obj h ≫ (D.mapComp (f ≫ g) h).inv := by
  show (D.map a d).map (D.associatorIso f g h).inv = _
  simp [associatorIso]

/-- The left unitor, in `B`. -/
theorem map_leftUnitor_hom (f : a ⟶ b) :
    (D.map a b).map (λ_ f).hom = (D.mapComp (𝟙 a) f).hom ≫
      (D.mapId a).hom ▷ (D.map a b).obj f ≫ (λ_ _).hom := by
  show (D.map a b).map (D.leftUnitorIso f).hom = _
  simp [leftUnitorIso]

/-- The inverse left unitor, in `B`. -/
theorem map_leftUnitor_inv (f : a ⟶ b) :
    (D.map a b).map (λ_ f).inv = (λ_ _).inv ≫
      (D.mapId a).inv ▷ (D.map a b).obj f ≫ (D.mapComp (𝟙 a) f).inv := by
  show (D.map a b).map (D.leftUnitorIso f).inv = _
  simp [leftUnitorIso]

/-- The right unitor, in `B`. -/
theorem map_rightUnitor_hom (f : a ⟶ b) :
    (D.map a b).map (ρ_ f).hom = (D.mapComp f (𝟙 b)).hom ≫
      (D.map a b).obj f ◁ (D.mapId b).hom ≫ (ρ_ _).hom := by
  show (D.map a b).map (D.rightUnitorIso f).hom = _
  simp [rightUnitorIso]

/-- The inverse right unitor, in `B`. -/
theorem map_rightUnitor_inv (f : a ⟶ b) :
    (D.map a b).map (ρ_ f).inv = (ρ_ _).inv ≫
      (D.map a b).obj f ◁ (D.mapId b).inv ≫ (D.mapComp f (𝟙 b)).inv := by
  show (D.map a b).map (D.rightUnitorIso f).inv = _
  simp [rightUnitorIso]

section Adjunction

variable {f : a ⟶ b} {g : b ⟶ a}

/-- An adjunction of the transported bicategory gives one in `B`. -/
noncomputable def mapAdjunction (h : Bicategory.Adjunction f g) :
    Bicategory.Adjunction ((D.map a b).obj f) ((D.map b a).obj g) where
  unit := (D.mapId a).inv ≫ (D.map a a).map h.unit ≫ (D.mapComp f g).hom
  counit := (D.mapComp g f).inv ≫ (D.map b b).map h.counit ≫ (D.mapId b).hom
  left_triangle := by
    have e := congrArg (D.map a b).map h.left_triangle
    simp [leftZigzag, bicategoricalComp, map_whiskerLeft, map_whiskerRight, map_associator_hom,
      map_leftUnitor_hom, map_rightUnitor_inv] at e ⊢
    apply (cancel_epi ((D.mapId a).hom ▷ (D.map a b).obj f)).1
    apply (cancel_mono ((D.map a b).obj f ◁ (D.mapId b).inv ≫ (D.mapComp f (𝟙 b)).inv)).1
    simpa using e
  right_triangle := by
    have e := congrArg (D.map b a).map h.right_triangle
    simp [rightZigzag, bicategoricalComp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
      map_leftUnitor_inv, map_rightUnitor_hom] at e ⊢
    apply (cancel_epi ((D.map b a).obj g ◁ (D.mapId a).hom)).1
    apply (cancel_mono ((D.mapId b).inv ▷ (D.map b a).obj g ≫ (D.mapComp (𝟙 b) g).inv)).1
    simpa using e

/-- An adjunction in `B` between comparisons gives one in the transported bicategory. -/
noncomputable def liftAdjunction
    (h : Bicategory.Adjunction ((D.map a b).obj f) ((D.map b a).obj g)) :
    Bicategory.Adjunction f g where
  unit := (D.map a a).preimage ((D.mapId a).hom ≫ h.unit ≫ (D.mapComp f g).inv)
  counit := (D.map b b).preimage ((D.mapComp g f).hom ≫ h.counit ≫ (D.mapId b).inv)
  left_triangle := (D.map a b).map_injective (by
    have e := h.left_triangle
    simp [leftZigzag, bicategoricalComp, map_whiskerLeft, map_whiskerRight, map_associator_hom,
      map_leftUnitor_hom, map_rightUnitor_inv] at e ⊢
    simp [reassoc_of% e])
  right_triangle := (D.map b a).map_injective (by
    have e := h.right_triangle
    simp [rightZigzag, bicategoricalComp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
      map_leftUnitor_inv, map_rightUnitor_hom] at e ⊢
    simp [reassoc_of% e])

end Adjunction

end TransportData

end BraidedDualizability
