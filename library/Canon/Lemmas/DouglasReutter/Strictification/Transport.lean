import Canon.Lemmas.DouglasReutter.Strictification.Words
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Identifications and transports of morphisms

In a strict 2-category a composite of 2-morphisms is formed along equalities of 1-morphisms.
An identification is an identity along such an equality, and a morphism is a transport of
another one when the two differ by identifications at the source and at the target.

## Main definitions

* `DouglasReutter.IsIdentification f`: identifications.
* `DouglasReutter.IsTransport f g`: transports.
-/

universe v u

open CategoryTheory

namespace DouglasReutter

/-- A morphism is an identification when it is the identity along an equality of its source and
its target. -/
def IsIdentification {D : Type*} [Category D] {X Y : D} (f : X ⟶ Y) : Prop :=
  ∃ h : X = Y, f = eqToHom h

namespace IsIdentification

variable {D : Type*} [Category D] {X Y Z : D}

/-- An identity along an equality is an identification. -/
theorem eqToHom (h : X = Y) : IsIdentification (eqToHom h) :=
  ⟨h, rfl⟩

/-- A composite of identifications is an identification. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIdentification f) (hg : IsIdentification g) :
    IsIdentification (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', eqToHom_trans h h'⟩

/-- A functor takes identifications to identifications. -/
theorem map {E : Type*} [Category E] (F : D ⥤ E) {f : X ⟶ Y} (hf : IsIdentification f) :
    IsIdentification (F.map f) := by
  obtain ⟨h, rfl⟩ := hf
  exact ⟨congrArg F.obj h, eqToHom_map F h⟩

/-- Two identifications between the same objects are equal. -/
theorem eq {f g : X ⟶ Y} (hf : IsIdentification f) (hg : IsIdentification g) : f = g := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  rfl

/-- An identity is an identification. -/
theorem id (X : D) : IsIdentification (𝟙 X) :=
  ⟨rfl, rfl⟩

variable {B : Type*} [Bicategory B] {a b c : B}

/-- Composing an identification with a 1-morphism on the left gives an identification. -/
theorem whiskerLeft (u : a ⟶ b) {f g : b ⟶ c} {η : f ⟶ g} (hη : IsIdentification η) :
    IsIdentification (Bicategory.whiskerLeft u η) := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, by simp⟩

/-- Composing an identification with a 1-morphism on the right gives an identification. -/
theorem whiskerRight {f g : a ⟶ b} {η : f ⟶ g} (hη : IsIdentification η) (u : b ⟶ c) :
    IsIdentification (Bicategory.whiskerRight η u) := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, by simp⟩

end IsIdentification

/-- A morphism is a transport of another when it is that morphism between identifications. -/
def IsTransport {D : Type*} [Category D] {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (h : X = X') (h' : Y' = Y), f = eqToHom h ≫ g ≫ eqToHom h'

namespace IsTransport

variable {D : Type*} [Category D] {X Y Z X' Y' Z' X'' Y'' : D}

/-- A morphism is a transport of itself. -/
theorem refl (f : X ⟶ Y) : IsTransport f f :=
  ⟨rfl, rfl, by simp⟩

/-- A transport of a transport is a transport. -/
theorem trans {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''} (hfg : IsTransport f g)
    (hgh : IsTransport g h) : IsTransport f h := by
  obtain ⟨rfl, rfl, rfl⟩ := hfg
  obtain ⟨rfl, rfl, rfl⟩ := hgh
  exact ⟨rfl, rfl, by simp⟩

/-- The relation of being transports of each other is symmetric. -/
theorem symm {f : X ⟶ Y} {g : X' ⟶ Y'} (hfg : IsTransport f g) : IsTransport g f := by
  obtain ⟨rfl, rfl, rfl⟩ := hfg
  exact ⟨rfl, rfl, by simp⟩

/-- Transports compose. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hf : IsTransport f f') (hg : IsTransport g g') : IsTransport (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨-, rfl, rfl⟩ := hg
  exact ⟨rfl, rfl, by simp⟩

/-- An identification in front changes a morphism into a transport of it. -/
theorem ident_comp {f : X ⟶ Y} {g : Y ⟶ Z} {g' : X' ⟶ Y'} (hf : IsIdentification f)
    (hg : IsTransport g g') : IsTransport (f ≫ g) g' := by
  obtain ⟨rfl, rfl⟩ := hf
  simpa using hg

/-- An identification behind changes a morphism into a transport of it. -/
theorem comp_ident {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} (hg : IsIdentification g)
    (hf : IsTransport f f') : IsTransport (f ≫ g) f' := by
  obtain ⟨rfl, rfl⟩ := hg
  simpa using hf

/-- Transports with the same source and target of one morphism are equal. -/
theorem eq {f f' : X ⟶ Y} {g : X' ⟶ Y'} (hf : IsTransport f g) (hf' : IsTransport f' g) :
    f = f' := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨-, -, rfl⟩ := hf'
  rfl

/-- A transport of a morphism is heterogeneously equal to it. -/
theorem heq {f : X ⟶ Y} {g : X' ⟶ Y'} (hfg : IsTransport f g) : HEq f g := by
  obtain ⟨rfl, rfl, rfl⟩ := hfg
  simp

/-- A functor takes transports to transports. -/
theorem map {E : Type*} [Category E] (F : D ⥤ E) {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hfg : IsTransport f g) : IsTransport (F.map f) (F.map g) := by
  obtain ⟨rfl, rfl, rfl⟩ := hfg
  exact ⟨rfl, rfl, by simp⟩

end IsTransport

namespace SignedWord

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {w w' x x' : SignedWord C}

/-- Tensoring a transport with equal words on the right gives a transport. -/
theorem isTransport_whiskerRight {f : w ⟶ x} {g : w' ⟶ x'} (hfg : IsTransport f g)
    {u u' : SignedWord C} (hu : u = u') : IsTransport (f ▷ u) (g ▷ u') := by
  subst hu
  exact hfg.map (MonoidalCategory.tensorRight u)

/-- Tensoring a transport with equal words on the left gives a transport. -/
theorem isTransport_whiskerLeft {f : w ⟶ x} {g : w' ⟶ x'} (hfg : IsTransport f g)
    {u u' : SignedWord C} (hu : u = u') : IsTransport (u ◁ f) (u' ◁ g) := by
  subst hu
  exact hfg.map (MonoidalCategory.tensorLeft u)

/-- Tensoring with an empty word on the left gives a transport. -/
theorem isTransport_empty_whiskerLeft {f : w ⟶ x} {g : w' ⟶ x'} (hfg : IsTransport f g)
    {u : SignedWord C} (hu : u.letters = []) : IsTransport (u ◁ f) g := by
  obtain rfl : u = 𝟙_ (SignedWord C) := SignedWord.ext hu
  refine IsTransport.trans ⟨SignedWord.ext (List.nil_append _),
    SignedWord.ext (List.nil_append _).symm, ?_⟩ hfg
  rw [id_whiskerLeft]
  rfl

/-- Tensoring with an empty word on the right gives a transport. -/
theorem isTransport_whiskerRight_empty {f : w ⟶ x} {g : w' ⟶ x'} (hfg : IsTransport f g)
    {u : SignedWord C} (hu : u.letters = []) : IsTransport (f ▷ u) g := by
  obtain rfl : u = 𝟙_ (SignedWord C) := SignedWord.ext hu
  refine IsTransport.trans ⟨SignedWord.ext (List.append_nil _),
    SignedWord.ext (List.append_nil _).symm, ?_⟩ hfg
  rw [whiskerRight_id]
  rfl

end SignedWord

end DouglasReutter
