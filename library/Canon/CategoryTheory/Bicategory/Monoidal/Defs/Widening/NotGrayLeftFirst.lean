import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Mathlib.CategoryTheory.Monoidal.Free.Basic

universe v u

namespace CategoryTheory.Bicategory.LeftFirstNotGray

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

section Model

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor homomorphism `LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C` of a
monoidal category `C`: `⊗` on objects and on morphisms, trivial 2-cells.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldTensor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := ⟨f.1.as ⊗ₘ f.2.as⟩
  map₂ η := eqToHom (Discrete.ext
    (congrArg₂ (· ⊗ₘ ·) (Discrete.eq_of_hom η.1) (Discrete.eq_of_hom η.2)))
  mapId X := eqToIso (Discrete.ext (id_tensorHom_id X.1.as X.2.as))
  mapComp f g := eqToIso (Discrete.ext (tensorHom_comp_tensorHom f.1.as f.2.as g.1.as g.2.as).symm)
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- The associator `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` of `LocallyDiscrete C`, components `α_`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldAssocHom :
    Pseudofunctor.StrongTrans (tensorLeftAssoc (ldTensor C)) (tensorRightAssoc (ldTensor C)) where
  app X := ⟨(α_ X.1.1.as X.1.2.as X.2.as).hom⟩
  naturality f := eqToIso (Discrete.ext (associator_naturality f.1.1.as f.1.2.as f.2.as))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The inverse associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` of `LocallyDiscrete C`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldAssocInv :
    Pseudofunctor.StrongTrans (tensorRightAssoc (ldTensor C)) (tensorLeftAssoc (ldTensor C)) where
  app X := ⟨(α_ X.1.1.as X.1.2.as X.2.as).inv⟩
  naturality f := eqToIso (Discrete.ext (associator_inv_naturality f.1.1.as f.1.2.as f.2.as))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The tensor and associator on `LocallyDiscrete C`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldS : TensorAssociator (LocallyDiscrete C) where
  tensor := ldTensor C
  associator :=
    { hom := ldAssocHom C
      inv := ldAssocInv C
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (α_ X.1.1.as X.1.2.as X.2.as).hom_inv_id.symm))
        (fun _ => Subsingleton.elim _ _)
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (α_ X.1.1.as X.1.2.as X.2.as).inv_hom_id))
        (fun _ => Subsingleton.elim _ _)
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext
        fun _ => Subsingleton.elim _ _) }

/-- The left unitor `I ⊗ X ⟶ X` of `LocallyDiscrete C`, components `λ_`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldLeftHom : Pseudofunctor.StrongTrans
    ((Bicategory.Prod.sectR (⟨𝟙_ C⟩ : LocallyDiscrete C) (LocallyDiscrete C)).toPseudofunctor.comp
      (ldTensor C)) (Pseudofunctor.id (LocallyDiscrete C)) where
  app X := ⟨(λ_ X.as).hom⟩
  naturality {X Y} f := eqToIso (Discrete.ext (by
    change (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ (λ_ Y.as).hom = (λ_ X.as).hom ≫ f.as
    simp))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The inverse left unitor `X ⟶ I ⊗ X` of `LocallyDiscrete C`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldLeftInv : Pseudofunctor.StrongTrans (Pseudofunctor.id (LocallyDiscrete C))
    ((Bicategory.Prod.sectR (⟨𝟙_ C⟩ : LocallyDiscrete C) (LocallyDiscrete C)).toPseudofunctor.comp
      (ldTensor C)) where
  app X := ⟨(λ_ X.as).inv⟩
  naturality {X Y} f := eqToIso (Discrete.ext (by
    change f.as ≫ (λ_ Y.as).inv = (λ_ X.as).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f.as)
    simp))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The right unitor `X ⊗ I ⟶ X` of `LocallyDiscrete C`, components `ρ_`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldRightHom : Pseudofunctor.StrongTrans
    ((Bicategory.Prod.sectL (LocallyDiscrete C) (⟨𝟙_ C⟩ : LocallyDiscrete C)).toPseudofunctor.comp
      (ldTensor C)) (Pseudofunctor.id (LocallyDiscrete C)) where
  app X := ⟨(ρ_ X.as).hom⟩
  naturality {X Y} f := eqToIso (Discrete.ext (by
    change (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y.as).hom = (ρ_ X.as).hom ≫ f.as
    simp))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The inverse right unitor `X ⟶ X ⊗ I` of `LocallyDiscrete C`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldRightInv : Pseudofunctor.StrongTrans (Pseudofunctor.id (LocallyDiscrete C))
    ((Bicategory.Prod.sectL (LocallyDiscrete C) (⟨𝟙_ C⟩ : LocallyDiscrete C)).toPseudofunctor.comp
      (ldTensor C)) where
  app X := ⟨(ρ_ X.as).inv⟩
  naturality {X Y} f := eqToIso (Discrete.ext (by
    change f.as ≫ (ρ_ Y.as).inv = (ρ_ X.as).inv ≫ (f.as ⊗ₘ 𝟙 (𝟙_ C))
    simp))
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- The unit `𝟙_ C` with the unitors `λ_`, `ρ_` of `LocallyDiscrete C`.

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
def ldU : TensorUnit (ldS C) where
  unit := ⟨𝟙_ C⟩
  leftUnitor :=
    { hom := ldLeftHom C
      inv := ldLeftInv C
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (λ_ X.as).hom_inv_id.symm))
        (fun _ => Subsingleton.elim _ _)
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (λ_ X.as).inv_hom_id))
        (fun _ => Subsingleton.elim _ _)
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext
        fun _ => Subsingleton.elim _ _) }
  rightUnitor :=
    { hom := ldRightHom C
      inv := ldRightInv C
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (ρ_ X.as).hom_inv_id.symm))
        (fun _ => Subsingleton.elim _ _)
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun X => eqToIso (Discrete.ext (ρ_ X.as).inv_hom_id))
        (fun _ => Subsingleton.elim _ _)
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext
        fun _ => Subsingleton.elim _ _) }

end Model

/-- The instance: the locally discrete bicategory of the free monoidal category on `Bool`
(objects formal bracketed words in `true`, `false` and a unit; 1-cells the formal composites of
associators and unitors, up to the monoidal relations).

See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
abbrev FreeLD : Type := LocallyDiscrete (FreeMonoidalCategory Bool)

/-- The source's standing assumption fails at the instance: for no pentagonator and no 2-unitors is
`(ldS, ldU)` a Gray monoid, since the
unit object `unit` and `unit ⊗ unit` are distinct formal expressions (clause
`tensorObj_unit_left`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
theorem not_isGrayMonoid (π : Pentagonator (ldS (FreeMonoidalCategory Bool)))
    (ν : TwoUnitors (ldU (FreeMonoidalCategory Bool))) :
    ¬ IsGrayMonoid (ldS (FreeMonoidalCategory Bool)) π ν := by
  intro h
  have e : FreeMonoidalCategory.tensor (FreeMonoidalCategory.unit : FreeMonoidalCategory Bool)
      FreeMonoidalCategory.unit = FreeMonoidalCategory.unit :=
    congrArg LocallyDiscrete.as (h.tensorObj_unit_left ⟨FreeMonoidalCategory.unit⟩)
  cases e

/-- At the instance (no Gray monoid) the left-first tensor of 1-cells is defined and agrees with
the plain `⊗ⁿ` for every `n`: the hom-categories being discrete, `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g`
holds by the functoriality of `⊗` in `FreeMonoidalCategory Bool`, with no Gray-monoid clause.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
theorem tensorPowHomLeftFirst_eq_tensorPowHom :
    ∀ {n : ℕ} {x y : Fin n → FreeLD} (f : ∀ i, x i ⟶ y i),
      tensorPowHomLeftFirst (ldS (FreeMonoidalCategory Bool)) (ldU _) f =
        tensorPowHom (ldS (FreeMonoidalCategory Bool)) (ldU _) f
  | 0, _, _, _ => rfl
  | n + 1, x, y, f => by
    have ih := tensorPowHomLeftFirst_eq_tensorPowHom fun i : Fin n => f i.succ
    refine (congrArg (fun g => (ldS (FreeMonoidalCategory Bool)).tensorHom (f 0) (𝟙 _) ≫
      (ldS (FreeMonoidalCategory Bool)).tensorHom (𝟙 (y 0)) g) ih).trans ?_
    refine Discrete.ext ?_
    change ((f 0).as ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ (tensorPowHom _ (ldU _) fun i : Fin n => f i.succ).as) =
      (f 0).as ⊗ₘ (tensorPowHom _ (ldU _) fun i : Fin n => f i.succ).as
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- The value at two 1-cells: `f₀ ⊗ f₁` by the left-first convention is, at the instance, the
morphism `f₀ ⊗ (f₁ ⊗ 1_I)` of `FreeMonoidalCategory Bool` (the right-nested `⊗²` closes with the
unit).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
theorem tensorPowHomLeftFirst_two_as {x y : Fin 2 → FreeLD} (f : ∀ i, x i ⟶ y i) :
    (tensorPowHomLeftFirst (ldS (FreeMonoidalCategory Bool)) (ldU _) f).as =
      (f 0).as ⊗ₘ ((f 1).as ⊗ₘ 𝟙 FreeMonoidalCategory.unit) := by
  rw [tensorPowHomLeftFirst_eq_tensorPowHom]
  rfl

/-- The interchange `Σ_{f,g}` at the instance (no Gray monoid), at the left unitor `unit ⊗ true ⟶
true` and the right unitor `false ⊗ unit ⟶ false`, non-identity 1-cells between distinct objects:
it is defined, and, the instance being locally discrete, its 2-cell is an identity (degenerate at
the level of 2-cells: `(f ⊗ 1) ≫ (1 ⊗ g) = (1 ⊗ g) ≫ (f ⊗ 1)` holds as 1-cells here).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
pdf p. 6.
Catalogue: qt-not-first-the-maps-on-the-left-convention-for-f1-fn-in-a-gray-mo. -/
theorem tensorInterchange_hom_eq_eqToHom :
    let I := (ldS (FreeMonoidalCategory Bool)).tensorInterchange
      (⟨(λ_ (FreeMonoidalCategory.of true)).hom⟩ :
        (⟨FreeMonoidalCategory.unit ⊗ FreeMonoidalCategory.of true⟩ : FreeLD) ⟶
          ⟨FreeMonoidalCategory.of true⟩)
      (⟨(ρ_ (FreeMonoidalCategory.of false)).hom⟩ :
        (⟨FreeMonoidalCategory.of false ⊗ FreeMonoidalCategory.unit⟩ : FreeLD) ⟶
          ⟨FreeMonoidalCategory.of false⟩)
    I.hom = eqToHom (Discrete.ext (Discrete.eq_of_hom I.hom)) :=
  Subsingleton.elim _ _

end CategoryTheory.Bicategory.LeftFirstNotGray
