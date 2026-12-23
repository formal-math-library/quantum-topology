import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Mates

/-!
# Values read through isomorphisms

A 2-morphism between 1-morphisms isomorphic to images is a value, read through the isomorphisms,
if its conjugate is an image. Reading composites through the composite isomorphisms, such values
are closed under composition and the whiskerings and include the associators and the unitors.

## Main definitions

* `CobordismLow.Generation.compValueIso`: the value of a composite.
* `CobordismLow.Generation.IsReadValue`: values read through isomorphisms.

## Main results

* `CobordismLow.Generation.IsReadValue.comp`, `CobordismLow.Generation.IsReadValue.whiskerLeft`,
  `CobordismLow.Generation.IsReadValue.whiskerRight`.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace CobordismLow.Generation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : Pseudofunctor B C} {a b c d : B}

/-- The value of a composite, from values of its factors. -/
abbrev compValueIso {f : a ⟶ b} {g : b ⟶ c} {f' : F.obj a ⟶ F.obj b} {g' : F.obj b ⟶ F.obj c}
    (i : F.map f ≅ f') (j : F.map g ≅ g') : F.map (f ≫ g) ≅ f' ≫ g' :=
  F.mapComp f g ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso f' j

/-- A 2-morphism which is an image, read through values of its ends. -/
def IsReadValue {f g : a ⟶ b} {f' g' : F.obj a ⟶ F.obj b} (i : F.map f ≅ f') (j : F.map g ≅ g')
    (x : f' ⟶ g') : Prop :=
  IsValue F (i.hom ≫ x ≫ j.inv)

/-- An image is a value, read through any values of its ends. -/
theorem isReadValue_map₂ {f g : a ⟶ b} {f' g' : F.obj a ⟶ F.obj b} (i : F.map f ≅ f')
    (j : F.map g ≅ g') (y : f ⟶ g) : IsReadValue i j (i.inv ≫ F.map₂ y ≫ j.hom) :=
  ⟨y, by simp⟩

/-- A cell carried to a given one is a value. -/
theorem isReadValue_of_eq {f g : a ⟶ b} {f' g' : F.obj a ⟶ F.obj b} {i : F.map f ≅ f'}
    {j : F.map g ≅ g'} {x : f' ⟶ g'} (y : f ⟶ g) (h : F.map₂ y ≫ j.hom = i.hom ≫ x) :
    IsReadValue i j x :=
  ⟨y, by rw [← Category.assoc, Iso.eq_comp_inv, h]⟩

namespace IsReadValue

/-- Composites of values are values. -/
theorem comp {f g h : a ⟶ b} {f' g' h' : F.obj a ⟶ F.obj b} {i : F.map f ≅ f'}
    {j : F.map g ≅ g'} {k : F.map h ≅ h'} {x : f' ⟶ g'} {x' : g' ⟶ h'} (hx : IsReadValue i j x)
    (hx' : IsReadValue j k x') : IsReadValue i k (x ≫ x') := by
  have := IsValue.comp hx hx'
  unfold IsReadValue
  simpa using this

/-- Values whiskered on the left are values. -/
theorem whiskerLeft {f : a ⟶ b} {g g' : b ⟶ c} {f' : F.obj a ⟶ F.obj b}
    {h h' : F.obj b ⟶ F.obj c} (i : F.map f ≅ f') {j : F.map g ≅ h} {j' : F.map g' ≅ h'}
    {x : h ⟶ h'} (hx : IsReadValue j j' x) :
    IsReadValue (compValueIso i j) (compValueIso i j') (f' ◁ x) := by
  have := IsValue.whiskerLeft f hx
  unfold IsReadValue
  convert this using 1
  simp [whisker_exchange_assoc]

/-- Values whiskered on the right are values. -/
theorem whiskerRight {f f' : a ⟶ b} {g : b ⟶ c} {h h' : F.obj a ⟶ F.obj b}
    {k : F.obj b ⟶ F.obj c} {i : F.map f ≅ h} {i' : F.map f' ≅ h'} (j : F.map g ≅ k)
    {x : h ⟶ h'} (hx : IsReadValue i i' x) :
    IsReadValue (compValueIso i j) (compValueIso i' j) (x ▷ k) := by
  have := IsValue.whiskerRight g hx
  unfold IsReadValue
  convert this using 1
  simp [whisker_exchange_assoc]

end IsReadValue

/-- The associator is a value. -/
theorem isReadValue_associator {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : F.obj a ⟶ F.obj b}
    {g' : F.obj b ⟶ F.obj c} {h' : F.obj c ⟶ F.obj d} (i : F.map f ≅ f') (j : F.map g ≅ g')
    (k : F.map h ≅ h') :
    IsReadValue (compValueIso (compValueIso i j) k) (compValueIso i (compValueIso j k))
      (α_ f' g' h').hom := by
  refine isReadValue_of_eq (α_ f g h).hom ?_
  simp [F.map₂_associator, whisker_exchange_assoc]

/-- The inverse of the associator is a value. -/
theorem isReadValue_associator_inv {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {f' : F.obj a ⟶ F.obj b} {g' : F.obj b ⟶ F.obj c} {h' : F.obj c ⟶ F.obj d}
    (i : F.map f ≅ f') (j : F.map g ≅ g') (k : F.map h ≅ h') :
    IsReadValue (compValueIso i (compValueIso j k)) (compValueIso (compValueIso i j) k)
      (α_ f' g' h').inv := by
  refine isReadValue_of_eq (α_ f g h).inv ?_
  simp [F.map₂_iso_inv, F.map₂_associator]
  rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]

/-- The left unitor is a value. -/
theorem isReadValue_leftUnitor {f : a ⟶ b} {f' : F.obj a ⟶ F.obj b} (i : F.map f ≅ f') :
    IsReadValue (compValueIso (F.mapId a) i) i (λ_ f').hom := by
  refine isReadValue_of_eq (λ_ f).hom ?_
  simp [F.map₂_left_unitor]

/-- The inverse of the left unitor is a value. -/
theorem isReadValue_leftUnitor_inv {f : a ⟶ b} {f' : F.obj a ⟶ F.obj b} (i : F.map f ≅ f') :
    IsReadValue i (compValueIso (F.mapId a) i) (λ_ f').inv := by
  refine isReadValue_of_eq (λ_ f).inv ?_
  simp [F.map₂_iso_inv, F.map₂_left_unitor]

end CobordismLow.Generation
