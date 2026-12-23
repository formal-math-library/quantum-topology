/-
Objects with tags for colours that are drawn and colours that are invisible.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour

/-!
# Tagged objects

A tagged object of a monoidal category `C` is an object with two marks, whether it has a visible
and whether it has an invisible factor; without a visible factor it comes with an isomorphism to
the unit.  With the morphisms of `C` the tagged objects form a category, braided and right rigid
with `C`, and forgetting the tags carries products, the unit and duals to themselves.  The tags of
a product are those of its factors, so the bases of a coupon show whether its legs are visible.

A morphism between products without visible factors is canonical when it respects the
isomorphisms to the unit.

## Main definitions

* `FieldTheoryResults.RTDefect.Tagged C`: the category of tagged objects.
* `FieldTheoryResults.RTDefect.Tagged.forget`: forgetting the tags.
* `FieldTheoryResults.RTDefect.Tagged.ofVisible`, `FieldTheoryResults.RTDefect.Tagged.ofInvisible`: the two tags.
* `FieldTheoryResults.RTDefect.Tagged.Respects`: the canonical morphisms.

## Main results

* `FieldTheoryResults.RTDefect.Tagged.isRecolouring_forget`: forgetting the tags is a recolouring.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- An object with its tags, and an isomorphism to the unit if it has no visible factor. -/
structure Tagged (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object. -/
  obj : C
  /-- It has a visible factor. -/
  visible : Bool
  /-- It has an invisible factor. -/
  invisible : Bool
  /-- Without visible factor it is the unit. -/
  unitIso : visible = false → (obj ≅ 𝟙_ C)

namespace Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphisms of tagged objects are those of the objects. -/
instance category : Category.{v} (Tagged C) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := CategoryStruct.comp (obj := C) f g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

/-- Forgetting the tags. -/
@[simps]
def forget : Tagged C ⥤ C where
  obj X := X.obj
  map f := f

instance faithful_forget : (forget : Tagged C ⥤ C).Faithful where
  map_injective h := h

instance full_forget : (forget : Tagged C ⥤ C).Full where
  map_surjective f := ⟨f, rfl⟩

/-- An isomorphism of objects is one of tagged objects. -/
@[simps]
def isoMk {X Y : Tagged C} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- A visible object. -/
def ofVisible (X : C) : Tagged C :=
  ⟨X, true, false, fun h => Bool.noConfusion h⟩

/-- An invisible object. -/
def ofInvisible {X : C} (e : X ≅ 𝟙_ C) : Tagged C :=
  ⟨X, false, true, fun _ => e⟩

/-- The tags of the factors and their isomorphisms combine in a product. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Tagged C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, X.visible || Y.visible, X.invisible || Y.invisible, fun h =>
    (X.unitIso (Bool.or_eq_false_iff.1 h).1 ⊗ᵢ Y.unitIso (Bool.or_eq_false_iff.1 h).2) ≪≫
      λ_ (𝟙_ C)⟩
  tensorUnit := ⟨𝟙_ C, false, false, fun _ => Iso.refl _⟩
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := C) f g
  whiskerLeft X _ _ f := MonoidalCategoryStruct.whiskerLeft (C := C) X.obj f
  whiskerRight f Y := MonoidalCategoryStruct.whiskerRight (C := C) f Y.obj
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := isoMk (λ_ X.obj)
  rightUnitor X := isoMk (ρ_ X.obj)

/-- The laws are those of `C`. -/
instance monoidalCategory : MonoidalCategory (Tagged C) where
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id (C := C) X.obj Y.obj
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := C) X.obj Y.obj
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight (C := C) X.obj Y.obj
  associator_naturality f₁ f₂ f₃ := MonoidalCategory.associator_naturality (C := C) f₁ f₂ f₃
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon W X Y Z := MonoidalCategory.pentagon (C := C) W.obj X.obj Y.obj Z.obj
  triangle X Y := MonoidalCategory.triangle (C := C) X.obj Y.obj

/-- Forgetting the tags is monoidal, with identities as structure morphisms. -/
def forgetCoreMonoidal : (forget : Tagged C ⥤ C).CoreMonoidal where
  εIso := Iso.refl (𝟙_ C)
  μIso X Y := Iso.refl (X.obj ⊗ Y.obj)
  μIso_hom_natural_left {X Y} f Z := by
    show forget.map f ▷ Z.obj ≫ 𝟙 (Y.obj ⊗ Z.obj) = 𝟙 (X.obj ⊗ Z.obj) ≫ forget.map f ▷ Z.obj
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right {X Y} Z f := by
    show Z.obj ◁ forget.map f ≫ 𝟙 (Z.obj ⊗ Y.obj) = 𝟙 (Z.obj ⊗ X.obj) ≫ Z.obj ◁ forget.map f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    show 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
        (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 (X.obj ⊗ Y.obj ⊗ Z.obj)
    simp
  left_unitality X := by
    show (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 (𝟙_ C ⊗ X.obj) ≫ (λ_ X.obj).hom
    simp
  right_unitality X := by
    show (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X.obj ⊗ 𝟙_ C) ≫ (ρ_ X.obj).hom
    simp

instance monoidal_forget : (forget : Tagged C ⥤ C).Monoidal :=
  forgetCoreMonoidal.toMonoidal

/-- The tags of a product of a list are those of its members. -/
theorem visible_tensorList :
    ∀ l : List (Tagged C), (RibbonGraphB.tensorList l).visible = l.any Tagged.visible
  | [] => rfl
  | [a] => by simp [RibbonGraphB.tensorList]
  | a :: b :: l => by
    rw [RibbonGraphB.tensorList, List.any_cons, ← visible_tensorList (b :: l)]
    rfl

/-- The invisible tag of a product of a list. -/
theorem invisible_tensorList :
    ∀ l : List (Tagged C), (RibbonGraphB.tensorList l).invisible = l.any Tagged.invisible
  | [] => rfl
  | [a] => by simp [RibbonGraphB.tensorList]
  | a :: b :: l => by
    rw [RibbonGraphB.tensorList, List.any_cons, ← invisible_tensorList (b :: l)]
    rfl

/-- A morphism of tagged objects as one of their objects. -/
abbrev toHom {X Y : Tagged C} (f : X ⟶ Y) : X.obj ⟶ Y.obj :=
  f

/-- A morphism respects the isomorphisms to the unit: it is canonical if its ends have no
visible factor. -/
def Respects {X Y : Tagged C} (f : X ⟶ Y) : Prop :=
  ∀ (hX : X.visible = false) (hY : Y.visible = false),
    toHom f ≫ (Y.unitIso hY).hom = (X.unitIso hX).hom

/-- The identity respects them. -/
theorem respects_id (X : Tagged C) : Respects (𝟙 X) := fun _ _ => Category.id_comp _

/-- A composite of morphisms that respect them does, if the middle has no visible factor
whenever the ends have none. -/
theorem Respects.comp {X Y Z : Tagged C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Respects f)
    (hg : Respects g) (h : X.visible = false → Y.visible = false) : Respects (f ≫ g) :=
  fun hX hZ => by
    show (toHom f ≫ toHom g) ≫ _ = _
    rw [Category.assoc, hg (h hX) hZ, hf hX (h hX)]

/-- So does an inverse. -/
theorem Respects.inv {X Y : Tagged C} {e : X ≅ Y} (he : Respects e.hom) : Respects e.inv :=
  fun hY hX => by
    rw [← he hX hY, ← Category.assoc]
    exact (congrArg (· ≫ _) (show toHom e.inv ≫ toHom e.hom = 𝟙 Y.obj from e.inv_hom_id)).trans
      (Category.id_comp _)

/-- A product of morphisms that respect them does. -/
theorem Respects.tensor {X Y X' Y' : Tagged C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Respects f)
    (hg : Respects g) : Respects (f ⊗ₘ g) := fun hX hY => by
  show (toHom f ⊗ₘ toHom g) ≫ ((Y.unitIso _).hom ⊗ₘ (Y'.unitIso _).hom) ≫
    (λ_ (𝟙_ C)).hom = ((X.unitIso _).hom ⊗ₘ (X'.unitIso _).hom) ≫ (λ_ (𝟙_ C)).hom
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    hf (Bool.or_eq_false_iff.1 hX).1 (Bool.or_eq_false_iff.1 hY).1,
    hg (Bool.or_eq_false_iff.1 hX).2 (Bool.or_eq_false_iff.1 hY).2]

/-- The left unitor respects them. -/
theorem respects_leftUnitor (X : Tagged C) : Respects (λ_ X).hom := fun hX hY => by
  show (λ_ X.obj).hom ≫ (X.unitIso hY).hom =
    (𝟙 (𝟙_ C) ⊗ₘ (X.unitIso hY).hom) ≫ (λ_ (𝟙_ C)).hom
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]

/-- The right unitor respects them. -/
theorem respects_rightUnitor (X : Tagged C) : Respects (ρ_ X).hom := fun hX hY => by
  show (ρ_ X.obj).hom ≫ (X.unitIso hY).hom =
    ((X.unitIso hY).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
  rw [MonoidalCategory.tensorHom_id, unitors_equal, MonoidalCategory.rightUnitor_naturality]

/-- The associator respects them. -/
theorem respects_associator (X Y Z : Tagged C) : Respects (α_ X Y Z).hom := fun hX hY => by
  show (α_ X.obj Y.obj Z.obj).hom ≫ ((X.unitIso _).hom ⊗ₘ
      (((Y.unitIso _).hom ⊗ₘ (Z.unitIso _).hom) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
    ((((X.unitIso _).hom ⊗ₘ (Y.unitIso _).hom) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ (Z.unitIso _).hom) ≫
      (λ_ (𝟙_ C)).hom
  generalize (X.unitIso _).hom = f, (Y.unitIso _).hom = g, (Z.unitIso _).hom = h
  have e₁ : f ⊗ₘ ((g ⊗ₘ h) ≫ (λ_ (𝟙_ C)).hom) = (f ⊗ₘ g ⊗ₘ h) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  have e₂ : ((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ h =
      ((f ⊗ₘ g) ⊗ₘ h) ≫ (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C := by
    rw [← unitors_equal, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  rw [e₁, e₂, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.associator_naturality,
    Category.assoc _ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom, MonoidalCategory.triangle]

section Rigid

variable [RightRigidCategory C]

/-- The unit is dual to an object identified with it. -/
abbrev unitPairing {X : C} (e : X ≅ 𝟙_ C) : ExactPairing X (𝟙_ C) :=
  @exactPairingCongrLeft C _ _ X (𝟙_ C) (𝟙_ C) exactPairingUnit e

/-- The dual of an object identified with the unit is identified with it. -/
def dualUnitIso {X : C} (e : X ≅ 𝟙_ C) : Xᘁ ≅ 𝟙_ C :=
  rightDualIso (inferInstance : ExactPairing X Xᘁ) (unitPairing e)

/-- The identifications respect the coevaluation. -/
theorem coevaluation_dualUnitIso {X : C} (e : X ≅ 𝟙_ C) :
    η_ X Xᘁ ≫ (e.hom ⊗ₘ (dualUnitIso e).hom) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  let p := unitPairing e
  have h := @coevaluation_comp_rightAdjointMate C _ _ X X
    (@HasRightDual.mk C _ _ X (𝟙_ C) p) ⟨Xᘁ⟩ (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h
  have h' : η_ X Xᘁ ≫ (X ◁ (dualUnitIso e).hom) = @ExactPairing.coevaluation C _ _ X (𝟙_ C) p := h
  rw [MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% h',
    show @ExactPairing.coevaluation C _ _ X (𝟙_ C) p = (ρ_ (𝟙_ C)).inv ≫ e.inv ▷ 𝟙_ C from rfl]
  simp [unitors_equal]

/-- The identifications respect the evaluation. -/
theorem evaluation_dualUnitIso {X : C} (e : X ≅ 𝟙_ C) :
    ((dualUnitIso e).inv ⊗ₘ e.inv) ≫ ε_ X Xᘁ = (λ_ (𝟙_ C)).hom := by
  let p := unitPairing e
  have h := @rightAdjointMate_comp_evaluation C _ _ X X
    ⟨Xᘁ⟩ (@HasRightDual.mk C _ _ X (𝟙_ C) p) (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  have h' : ((dualUnitIso e).inv ▷ X) ≫ ε_ X Xᘁ = @ExactPairing.evaluation C _ _ X (𝟙_ C) p := h
  rw [MonoidalCategory.tensorHom_def', Category.assoc, h',
    show @ExactPairing.evaluation C _ _ X (𝟙_ C) p = 𝟙_ C ◁ e.hom ≫ (ρ_ (𝟙_ C)).hom from rfl]
  simp [unitors_equal, unitors_inv_equal]

/-- The dual keeps the tags. -/
def dual (X : Tagged C) : Tagged C :=
  ⟨X.objᘁ, X.visible, X.invisible, fun h => dualUnitIso (X.unitIso h)⟩

/-- Duals are taken in `C`. -/
instance exactPairing (X : Tagged C) : ExactPairing X (dual X) where
  coevaluation' := η_ X.obj X.objᘁ
  evaluation' := ε_ X.obj X.objᘁ
  coevaluation_evaluation' := ExactPairing.coevaluation_evaluation X.obj X.objᘁ
  evaluation_coevaluation' := ExactPairing.evaluation_coevaluation X.obj X.objᘁ

instance rightRigidCategory : RightRigidCategory (Tagged C) where
  rightDual X := ⟨dual X⟩

/-- Forgetting the tags carries products, the unit and duals to themselves. -/
theorem isStrictOnObjects_forget :
    LatticeConjectures.Skein.IsStrictOnObjects (forget : Tagged C ⥤ C) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

end Rigid

section Braided

variable [BraidedCategory C]

/-- The braidings are those of `C`. -/
instance braidedCategory : BraidedCategory (Tagged C) where
  braiding X Y := isoMk (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    BraidedCategory.braiding_naturality_right (C := C) X.obj f
  braiding_naturality_left f Z := BraidedCategory.braiding_naturality_left (C := C) f Z.obj
  hexagon_forward X Y Z := BraidedCategory.hexagon_forward (C := C) X.obj Y.obj Z.obj
  hexagon_reverse X Y Z := BraidedCategory.hexagon_reverse (C := C) X.obj Y.obj Z.obj

instance braided_forget : (forget : Tagged C ⥤ C).Braided where
  braided X Y := by
    show 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 (Y.obj ⊗ X.obj)
    simp

/-- An automorphism of the identity of `C` on the tagged objects. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Tagged C) ≅ 𝟭 (Tagged C) :=
  NatIso.ofComponents (fun X => isoMk (θ.app X.obj)) fun f => θ.hom.naturality f

/-- Forgetting the tags is a recolouring. -/
theorem isRecolouring_forget [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    LatticeConjectures.Skein.IsRecolouring (forget : Tagged C ⥤ C) (twist θ) θ where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := HEq.rfl
  map_evaluation _ := HEq.rfl
  map_twist _ := rfl

end Braided

end Tagged

end FieldTheoryResults.RTDefect

end
