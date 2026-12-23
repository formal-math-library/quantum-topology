/-
The values of a strict homomorphism, up to equalities of their ends.
-/
import Canon.Lemmas.Bordism.StrictComposite

/-!
# Values of a strict homomorphism

The values of a strict homomorphism `F` at objects and 1-cells are here known by equalities only:
a value at `x` is an object `X` with `F x = X`.  Any two such values are equal, so in a statement
about arbitrary values one may take those that are composites, tensor products or structure cells.

## Main definitions

* `BordismB.StrictMaps.ObjVal`, `BordismB.StrictMaps.HomVal`: values of objects and of 1-cells.
* `BordismB.StrictMaps.twoVal`, `BordismB.StrictMaps.twoValIso`: the value of a 2-cell.
* `BordismB.StrictMaps.pseudofunctor`: the homomorphism `F` for a choice of values of the objects.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : StrictPseudofunctor C D)

/-- The value of an object, known by an equality only. -/
abbrev ObjVal (x : C) : Type u₂ :=
  {X : D // F.obj x = X}

/-- The value of a 1-cell, between values of its ends. -/
def HomVal {x y : C} (X : ObjVal F x) (Y : ObjVal F y) (f : x ⟶ y) : Type v₂ :=
  {u : X.1 ⟶ Y.1 // HEq (F.map f) u}

instance (x : C) : Subsingleton (ObjVal F x) :=
  ⟨fun a b => Subtype.ext (a.2.symm.trans b.2)⟩

instance {x y : C} (X : ObjVal F x) (Y : ObjVal F y) (f : x ⟶ y) : Subsingleton (HomVal F X Y f) :=
  ⟨fun a b => Subtype.ext (eq_of_heq (a.2.symm.trans b.2))⟩

variable {F} {x y z t : C} {X : ObjVal F x} {Y : ObjVal F y} {Z : ObjVal F z} {T : ObjVal F t}

/-- The value of a 1-cell. -/
def homVal (X : ObjVal F x) (Y : ObjVal F y) (f : x ⟶ y) : HomVal F X Y f :=
  ⟨cast (congrArg₂ (· ⟶ ·) X.2 Y.2) (F.map f), (cast_heq _ _).symm⟩

/-- Values of 1-cells between the same ends have the same 2-cells as the 1-cells. -/
theorem type_twoVal {f g : x ⟶ y} (u : HomVal F X Y f) (v : HomVal F X Y g) :
    (F.map f ⟶ F.map g) = (u.1 ⟶ v.1) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  rfl

/-- The value of a 2-cell. -/
def twoVal {f g : x ⟶ y} (u : HomVal F X Y f) (v : HomVal F X Y g) (η : f ⟶ g) : u.1 ⟶ v.1 :=
  cast (type_twoVal u v) (F.map₂ η)

/-- The value of a 2-cell is determined by an equality. -/
theorem twoVal_eq {f g : x ⟶ y} {u : HomVal F X Y f} {v : HomVal F X Y g} {η : f ⟶ g}
    {θ : u.1 ⟶ v.1} (h : HEq (F.map₂ η) θ) : twoVal u v η = θ :=
  eq_of_heq ((cast_heq _ _).trans h)

/-- The value of an invertible 2-cell. -/
def twoValIso {f g : x ⟶ y} (u : HomVal F X Y f) (v : HomVal F X Y g) (η : f ≅ g) : u.1 ≅ v.1 where
  hom := twoVal u v η.hom
  inv := twoVal v u η.inv
  hom_inv_id := by
    obtain ⟨X, rfl⟩ := X
    obtain ⟨Y, rfl⟩ := Y
    obtain ⟨u, ⟨⟩⟩ := u
    obtain ⟨v, ⟨⟩⟩ := v
    exact (F.map₂_comp _ _).symm.trans ((congrArg F.map₂ η.hom_inv_id).trans (F.map₂_id _))
  inv_hom_id := by
    obtain ⟨X, rfl⟩ := X
    obtain ⟨Y, rfl⟩ := Y
    obtain ⟨u, ⟨⟩⟩ := u
    obtain ⟨v, ⟨⟩⟩ := v
    exact (F.map₂_comp _ _).symm.trans ((congrArg F.map₂ η.inv_hom_id).trans (F.map₂_id _))

/-- The value of an invertible 2-cell is determined by an equality. -/
theorem twoValIso_eq {f g : x ⟶ y} {u : HomVal F X Y f} {v : HomVal F X Y g} {η : f ≅ g}
    {θ : u.1 ≅ v.1} (h : HEq (F.map₂ η.hom) θ.hom) : twoValIso u v η = θ :=
  Iso.ext (twoVal_eq h)

/-- The value of an invertible 2-cell gives that of its inverse. -/
theorem twoValIso_symm {f g : x ⟶ y} {u : HomVal F X Y f} {v : HomVal F X Y g} {η : f ≅ g}
    {θ : u.1 ≅ v.1} (h : twoValIso u v η = θ) : twoValIso v u η.symm = θ.symm :=
  congrArg Iso.symm h

/-- The value of an inverse is determined by an equality. -/
theorem twoValIso_eq_symm {f g : x ⟶ y} {u : HomVal F X Y f} {v : HomVal F X Y g} {η : f ≅ g}
    {θ : u.1 ≅ v.1} (h : HEq (F.map₂ η.hom) θ.hom) : twoValIso v u η.symm = θ.symm :=
  twoValIso_symm (twoValIso_eq h)

/-- The value of an invertible 2-cell gives that of the 2-cell. -/
theorem twoVal_hom {f g : x ⟶ y} {u : HomVal F X Y f} {v : HomVal F X Y g} {η : f ≅ g}
    {θ : u.1 ≅ v.1} (h : twoValIso u v η = θ) : twoVal u v η.hom = θ.hom :=
  congrArg Iso.hom h

/-- The value of an identity is the identity. -/
theorem homVal_id (i : HomVal F X X (𝟙 x)) : i.1 = 𝟙 X.1 := by
  obtain ⟨X, rfl⟩ := X
  exact eq_of_heq (i.2.symm.trans (heq_of_eq (F.map_id x)))

/-- The value of a composite is the composite of the values. -/
theorem homVal_comp {f : x ⟶ y} {g : y ⟶ z} (u : HomVal F X Y f) (v : HomVal F Y Z g)
    (c : HomVal F X Z (f ≫ g)) : c.1 = u.1 ≫ v.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  exact eq_of_heq (c.2.symm.trans (heq_of_eq (F.map_comp f g)))

/-- The identity of a value, as the value of the identity. -/
def idVal (X : ObjVal F x) : HomVal F X X (𝟙 x) :=
  ⟨𝟙 X.1, (homVal X X (𝟙 x)).2.trans (heq_of_eq (homVal_id _))⟩

/-- The composite of two values, as the value of the composite. -/
def HomVal.comp {f : x ⟶ y} {g : y ⟶ z} (u : HomVal F X Y f) (v : HomVal F Y Z g) :
    HomVal F X Z (f ≫ g) :=
  ⟨u.1 ≫ v.1, (homVal X Z (f ≫ g)).2.trans (heq_of_eq (homVal_comp u v _))⟩

section TwoCells

/-- The value of a composite of 2-cells is the composite of the values. -/
theorem twoValIso_trans {f g h : x ⟶ y} (u : HomVal F X Y f) (v : HomVal F X Y g)
    (w : HomVal F X Y h) (η : f ≅ g) (θ : g ≅ h) :
    twoValIso u w (η ≪≫ θ) = twoValIso u v η ≪≫ twoValIso v w θ := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨w, ⟨⟩⟩ := w
  exact Iso.ext (F.map₂_comp _ _)

/-- The value of a 2-cell whiskered on the left. -/
theorem twoValIso_whiskerLeftIso {f : x ⟶ y} {g h : y ⟶ z} (u : HomVal F X Y f)
    (v : HomVal F Y Z g) (w : HomVal F Y Z h) (η : g ≅ h) :
    twoValIso (u.comp v) (u.comp w) (whiskerLeftIso f η) =
      whiskerLeftIso u.1 (twoValIso v w η) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨w, ⟨⟩⟩ := w
  refine twoValIso_eq (HEq.trans ?_ (HEq.rfl : HEq (F.map f ◁ F.map₂ η.hom) _))
  simp [F.map₂_whisker_left, F.mapComp_eq_eqToIso]

/-- The value of a 2-cell whiskered on the right. -/
theorem twoValIso_whiskerRightIso {f g : x ⟶ y} {h : y ⟶ z} (u : HomVal F X Y f)
    (v : HomVal F X Y g) (w : HomVal F Y Z h) (η : f ≅ g) :
    twoValIso (u.comp w) (v.comp w) (whiskerRightIso η h) =
      whiskerRightIso (twoValIso u v η) w.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨w, ⟨⟩⟩ := w
  refine twoValIso_eq (HEq.trans ?_ (HEq.rfl : HEq (F.map₂ η.hom ▷ F.map h) _))
  simp [F.map₂_whisker_right, F.mapComp_eq_eqToIso]

/-- The value of a left unitor. -/
theorem twoValIso_leftUnitor {f : x ⟶ y} (u : HomVal F X Y f) :
    twoValIso ((idVal X).comp u) u (λ_ f) = λ_ u.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨u, ⟨⟩⟩ := u
  refine twoValIso_eq (HEq.trans ?_ (HEq.rfl : HEq (λ_ (F.map f)).hom _))
  simp [F.map₂_left_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]

end TwoCells

variable (F) in
/-- The homomorphism `F`, for a choice of values of the objects. -/
def pseudofunctor (V : ∀ x, ObjVal F x) : C ⥤ᵖ D where
  obj x := (V x).1
  map {x y} f := (homVal (V x) (V y) f).1
  map₂ η := twoVal (homVal _ _ _) (homVal _ _ _) η
  mapId x := eqToIso (homVal_id _)
  mapComp f g := eqToIso (homVal_comp _ _ _)
  map₂_id f := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    exact F.map₂_id f
  map₂_comp η θ := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    exact F.map₂_comp η θ
  map₂_whisker_left f _ _ η := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    refine (F.map₂_whisker_left f η).trans ?_
    simp only [F.mapComp_eq_eqToIso]
    rfl
  map₂_whisker_right η f := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    refine (F.map₂_whisker_right η f).trans ?_
    simp only [F.mapComp_eq_eqToIso]
    rfl
  map₂_associator f g h := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    refine (F.map₂_associator f g h).trans ?_
    simp only [F.mapComp_eq_eqToIso]
    rfl
  map₂_left_unitor f := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    refine (F.map₂_left_unitor f).trans ?_
    simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]
    rfl
  map₂_right_unitor f := by
    obtain rfl : V = fun x => ⟨F.obj x, rfl⟩ := Subsingleton.elim _ _
    refine (F.map₂_right_unitor f).trans ?_
    simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]
    rfl

end BordismB.StrictMaps
