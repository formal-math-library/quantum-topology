import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.Unique
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Hom.CompleteLattice

/-!
# The bicategory of complete lattices

Complete lattices are the presentable categories that are posets, and the maps between them that
preserve all suprema are the functors that preserve all colimits. With the pointwise order as
2-morphisms they form a bicategory with unique 2-morphisms, in which isomorphic 1-morphisms are
equal. Kan extensions of functors with values in it can be tested on elements.
-/

universe w₁ v₁ u₁ u

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.PowersetExtension

/-- A complete lattice, as an object of the bicategory of complete lattices, maps that preserve all
suprema, and pointwise inequalities. -/
structure SupLattice where
  /-- The elements of the lattice. -/
  carrier : Type u
  [lattice : CompleteLattice carrier]

namespace SupLattice

/-- The order of a complete lattice. -/
instance (X : SupLattice.{u}) : CompleteLattice X.carrier := X.lattice

/-- The bicategory of complete lattices, maps that preserve all suprema, and pointwise
inequalities. -/
instance : Bicategory SupLattice.{u} where
  Hom X Y := sSupHom X.carrier Y.carrier
  id X := sSupHom.id X.carrier
  comp f g := g.comp f
  homCategory X Y := inferInstance
  whiskerLeft f _ _ η := homOfLE fun x => leOfHom η (f x)
  whiskerRight η h := homOfLE fun x => OrderHomClass.mono h (leOfHom η x)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

variable {X Y Z : SupLattice.{u}}

/-- 2-morphisms between maps of complete lattices are unique. -/
instance (f g : X ⟶ Y) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (ULift (PLift (_ ≤ _))))

/-- The value at an element of a map of complete lattices. -/
def apply (f : X ⟶ Y) (x : X.carrier) : Y.carrier :=
  (show sSupHom X.carrier Y.carrier from f) x

/-- Maps of complete lattices with the same values are equal. -/
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, apply f x = apply g x) : f = g :=
  sSupHom.ext h

/-- The composite of two maps. -/
@[simp]
theorem apply_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    apply (f ≫ g) x = apply g (apply f x) := rfl

/-- Maps of complete lattices preserve suprema. -/
theorem apply_sSup (f : X ⟶ Y) (s : Set X.carrier) : apply f (sSup s) = sSup (apply f '' s) :=
  map_sSup (show sSupHom X.carrier Y.carrier from f) s

/-- A 2-morphism is a pointwise inequality. -/
theorem apply_le {f g : X ⟶ Y} (η : f ⟶ g) (x : X.carrier) : apply f x ≤ apply g x :=
  leOfHom (X := sSupHom X.carrier Y.carrier) η x

/-- Isomorphic maps have the same values. -/
theorem apply_eq_of_iso {f g : X ⟶ Y} (e : f ≅ g) (x : X.carrier) : apply f x = apply g x :=
  le_antisymm (apply_le e.hom x) (apply_le e.inv x)

/-- The 2-morphism of a pointwise inequality. -/
def homOfApplyLE {f g : X ⟶ Y} (h : ∀ x, apply f x ≤ apply g x) : f ⟶ g :=
  homOfLE (X := sSupHom X.carrier Y.carrier) h

/-- A 2-morphism is invertible when the inverse inequality holds. -/
theorem isIso_of_apply_le {f g : X ⟶ Y} (η : f ⟶ g) (h : ∀ x, apply g x ≤ apply f x) : IsIso η :=
  ⟨homOfApplyLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

variable {B B' : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.{w₁, v₁} B']

/-- A functor to complete lattices respects identities. -/
theorem apply_map_id (Ψ : B ⥤ᵖ SupLattice.{u}) (b : B) (x : (Ψ.obj b).carrier) :
    apply (Ψ.map (𝟙 b)) x = x :=
  apply_eq_of_iso (Ψ.mapId b) x

/-- A functor to complete lattices respects composition. -/
theorem apply_map_comp (Ψ : B ⥤ᵖ SupLattice.{u}) {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : (Ψ.obj a).carrier) : apply (Ψ.map (f ≫ g)) x = apply (Ψ.map g) (apply (Ψ.map f) x) :=
  apply_eq_of_iso (Ψ.mapComp f g) x

/-- The squares of a natural transformation of functors to complete lattices commute. -/
theorem apply_naturality {Ψ Ψ' : B ⥤ᵖ SupLattice.{u}} (α : Ψ ⟶ Ψ') {a b : B} (f : a ⟶ b)
    (x : (Ψ.obj a).carrier) :
    apply (α.app b) (apply (Ψ.map f) x) = apply (Ψ'.map f) (apply (α.app a) x) :=
  apply_eq_of_iso (α.naturality f) x

/-- A natural transformation of functors to complete lattices, from maps whose squares commute. -/
def transMk {Ψ Ψ' : B ⥤ᵖ SupLattice.{u}} (app : ∀ b, Ψ.obj b ⟶ Ψ'.obj b)
    (h : ∀ {a b : B} (f : a ⟶ b) (x : (Ψ.obj a).carrier),
      apply (app b) (apply (Ψ.map f) x) = apply (Ψ'.map f) (apply (app a) x)) : Ψ ⟶ Ψ' where
  app := app
  naturality f := eqToIso (hom_ext (h f))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Natural transformations of functors to complete lattices with the same values are isomorphic. -/
def transIso {Ψ Ψ' : B ⥤ᵖ SupLattice.{u}} {α β : Ψ ⟶ Ψ'}
    (h : ∀ b x, apply (α.app b) x = apply (β.app b) x) : α ≅ β :=
  StrongTrans.isoMk (fun b => eqToIso (hom_ext (h b))) fun _ => Subsingleton.elim _ _

/-- Modifications of natural transformations of functors to complete lattices are unique. -/
instance {Ψ Ψ' : B ⥤ᵖ SupLattice.{u}} (α β : Ψ ⟶ Ψ') : Subsingleton (α ⟶ β) :=
  ⟨fun _ _ => homCategory.ext fun _ => Subsingleton.elim _ _⟩

/-- A functor between categories with unique morphisms is an equivalence on cores when it reflects
isomorphism of objects and is essentially surjective. -/
theorem core_isEquivalence {A : Type*} [Category* A] {A' : Type*} [Category* A'] (L : A ⥤ A')
    [∀ a b : A, Subsingleton (a ⟶ b)] [∀ a b : A', Subsingleton (a ⟶ b)]
    (h₁ : ∀ a b, (L.obj a ≅ L.obj b) → Nonempty (a ≅ b)) (h₂ : ∀ b, ∃ a, Nonempty (L.obj a ≅ b)) :
    L.core.IsEquivalence where
  faithful := ⟨fun _ => Core.hom_ext (Subsingleton.elim _ _)⟩
  full := ⟨fun f => (h₁ _ _ f.iso).elim fun e => ⟨⟨e⟩, Core.hom_ext (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨a, ⟨e⟩⟩ := h₂ b.of
    exact ⟨⟨a⟩, ⟨Core.isoMk e⟩⟩⟩

/-- A left Kan extension of functors to complete lattices, tested on elements. -/
theorem isLeftKanExtension_of_apply {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ SupLattice.{u}}
    {Ψ : B' ⥤ᵖ SupLattice.{u}} (η : Φ ⟶ F.comp Ψ)
    (h₁ : ∀ (Ψ' : B' ⥤ᵖ SupLattice.{u}) (α β : Ψ ⟶ Ψ'), (∀ a x,
      apply (α.app (F.obj a)) (apply (η.app a) x) = apply (β.app (F.obj a)) (apply (η.app a) x)) →
        ∀ b x, apply (α.app b) x = apply (β.app b) x)
    (h₂ : ∀ (Ψ' : B' ⥤ᵖ SupLattice.{u}) (η' : Φ ⟶ F.comp Ψ'), ∃ α : Ψ ⟶ Ψ', ∀ a x,
      apply (α.app (F.obj a)) (apply (η.app a) x) = apply (η'.app a) x) :
    IsLeftKanExtension η := fun Ψ' =>
  core_isEquivalence _
    (fun α β e => ⟨transIso (h₁ Ψ' α β fun a x => apply_eq_of_iso (isoApp e a) x)⟩)
    (fun η' => (h₂ Ψ' η').imp fun _ h => ⟨transIso h⟩)

/-- A right Kan extension of functors to complete lattices, tested on elements. -/
theorem isRightKanExtension_of_apply {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ SupLattice.{u}}
    {Ψ : B' ⥤ᵖ SupLattice.{u}} (ε : F.comp Ψ ⟶ Φ)
    (h₁ : ∀ (Ψ' : B' ⥤ᵖ SupLattice.{u}) (α β : Ψ' ⟶ Ψ), (∀ a x,
      apply (ε.app a) (apply (α.app (F.obj a)) x) = apply (ε.app a) (apply (β.app (F.obj a)) x)) →
        ∀ b x, apply (α.app b) x = apply (β.app b) x)
    (h₂ : ∀ (Ψ' : B' ⥤ᵖ SupLattice.{u}) (ε' : F.comp Ψ' ⟶ Φ), ∃ α : Ψ' ⟶ Ψ, ∀ a x,
      apply (ε.app a) (apply (α.app (F.obj a)) x) = apply (ε'.app a) x) :
    IsRightKanExtension ε := fun Ψ' =>
  core_isEquivalence _
    (fun α β e => ⟨transIso (h₁ Ψ' α β fun a x => apply_eq_of_iso (isoApp e a) x)⟩)
    (fun ε' => (h₂ Ψ' ε').imp fun _ h => ⟨transIso h⟩)

end SupLattice

end ComplementaryLemmas.PowersetExtension
