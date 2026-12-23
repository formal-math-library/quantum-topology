/-
The adjoint equivalence between two pseudofunctors with equal values.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Laws
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity

/-!
# Pseudofunctors with equal values

Two pseudofunctors `G`, `H` whose values on objects are equal, and on 1-cells, 2-cells and the
comparison cells are equal along these equalities, are adjoint equivalent by a transformation
with identities as components and the unitor squares as naturality cells.

* `BordismPresentation.Universal.squareOfEq`: the unitor square at 1-cells equal along
  equalities of their ends.
* `BordismPresentation.Universal.comparisonOfEq`: the adjoint equivalence `G ≌ H`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

section Cells

variable {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The square formed by two 1-cells that are equal along equalities of their ends and these
equalities, filled by unitors. -/
def squareOfEq : {X X' Y Y' : M} → (h : X = X') → (h' : Y = Y') → {x : X ⟶ Y} → {y : X' ⟶ Y'} →
    HEq x y → (x ≫ eqToHom h' ≅ eqToHom h ≫ y)
  | _, _, _, _, rfl, rfl, x, _, .refl _ => idNat x

/-- The unit of the adjoint equivalence given by an equality of objects. -/
def unitOfEq : {X X' : M} → (h : X = X') → (𝟙 X ≅ eqToHom h ≫ eqToHom h.symm)
  | X, _, rfl => (ρ_ (𝟙 X)).symm

/-- The counit of the adjoint equivalence given by an equality of objects. -/
def counitOfEq : {X X' : M} → (h : X = X') → (eqToHom h.symm ≫ eqToHom h ≅ 𝟙 X')
  | X, _, rfl => ρ_ (𝟙 X)

/-- The unitor squares are natural in the 1-cell. -/
theorem squareOfEq_natural {X X' Y Y' : M} (h : X = X') (h' : Y = Y') {x y : X ⟶ Y}
    {x' y' : X' ⟶ Y'} (e : HEq x x') (e' : HEq y y') (η : x ⟶ y) (η' : x' ⟶ y')
    (hη : HEq η η') :
    η ▷ eqToHom h' ≫ (squareOfEq h h' e').hom =
      (squareOfEq h h' e).hom ≫ eqToHom h ◁ η' := by
  subst h h'
  cases e
  cases e'
  cases hη
  exact SymBicatId.core_natNat η

/-- The unitor squares respect comparisons with an identity. -/
theorem squareOfEq_id {X X' : M} (h : X = X') {g : X ⟶ X} {g' : X' ⟶ X'} (e : HEq g g')
    (i : g ≅ 𝟙 X) (i' : g' ≅ 𝟙 X') (hi : HEq i.hom i'.hom) :
    (squareOfEq h h e).hom ≫ eqToHom h ◁ i'.hom =
      i.hom ▷ eqToHom h ≫ (λ_ (eqToHom h)).hom ≫ (ρ_ (eqToHom h)).inv := by
  subst h
  cases e
  exact SymBicatId.core_natId i i' (eq_of_heq hi)

/-- The unitor squares respect comparisons with a composite. -/
theorem squareOfEq_comp {X X' Y Y' Z Z' : M} (h : X = X') (h' : Y = Y') (h'' : Z = Z')
    {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {fg' : X' ⟶ Z'}
    (ef : HEq f f') (eg : HEq g g') (efg : HEq fg fg') (i : fg ≅ f ≫ g) (i' : fg' ≅ f' ≫ g')
    (hi : HEq i.hom i'.hom) :
    (squareOfEq h h'' efg).hom ≫ eqToHom h ◁ i'.hom =
      i.hom ▷ eqToHom h'' ≫ (α_ _ _ _).hom ≫ f ◁ (squareOfEq h' h'' eg).hom ≫ (α_ _ _ _).inv ≫
        (squareOfEq h h' ef).hom ▷ g' ≫ (α_ _ _ _).hom := by
  subst h h' h''
  cases ef
  cases eg
  cases efg
  exact SymBicatId.core_natComp i i' (eq_of_heq hi)

/-- The units form a modification. -/
theorem unitOfEq_natural {X X' Y Y' : M} (h : X = X') (h' : Y = Y') {x : X ⟶ Y} {y : X' ⟶ Y'}
    (e : HEq x y) :
    x ◁ (unitOfEq h').hom ≫
        (pasteNat (squareOfEq h h' e) (squareOfEq h.symm h'.symm e.symm)).hom =
      (idNat x).hom ≫ (unitOfEq h).hom ▷ x := by
  subst h h'
  cases e
  exact SymBicatId.core_unit x

/-- The counits form a modification. -/
theorem counitOfEq_natural {X X' Y Y' : M} (h : X = X') (h' : Y = Y') {x : X ⟶ Y} {y : X' ⟶ Y'}
    (e : HEq x y) :
    y ◁ (counitOfEq h').hom ≫ (idNat y).hom =
      (pasteNat (squareOfEq h.symm h'.symm e.symm) (squareOfEq h h' e)).hom ≫
        (counitOfEq h).hom ▷ y := by
  subst h h'
  cases e
  exact SymBicatId.core_counit x

/-- The unit and counit satisfy the triangle identity. -/
theorem leftZigzagIso_unitOfEq {X X' : M} (h : X = X') :
    leftZigzagIso (unitOfEq h) (counitOfEq h) = λ_ (eqToHom h) ≪≫ (ρ_ (eqToHom h)).symm := by
  subst h
  apply Iso.ext
  simp only [leftZigzagIso_hom, leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
    Iso.refl_hom, Category.comp_id, whiskerRightIso_hom, id_whiskerRight,
    Iso.symm_hom]
  simp [unitOfEq, counitOfEq]

end Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {G H : B ⥤ᵖ C} (hobj : ∀ a : B, G.obj a = H.obj a)
  (hmap : ∀ {a b : B} (f : a ⟶ b), HEq (G.map f) (H.map f))
  (hmap₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (G.map₂ η) (H.map₂ η))
  (hmapId : ∀ a : B, HEq (G.mapId a).hom (H.mapId a).hom)
  (hmapComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    HEq (G.mapComp f g).hom (H.mapComp f g).hom)

/-- The transformation `G ⟶ H` with identity components between pseudofunctors with equal
values. -/
@[simps]
def transOfEq : G ⟶ H where
  app a := eqToHom (hobj a)
  naturality {a b} f := squareOfEq (hobj a) (hobj b) (hmap f)
  naturality_naturality {a b} {f g} η :=
    squareOfEq_natural (hobj a) (hobj b) (hmap f) (hmap g) _ _ (hmap₂ η)
  naturality_id a := squareOfEq_id (hobj a) (hmap _) _ _ (hmapId a)
  naturality_comp {a b c} f g :=
    squareOfEq_comp (hobj a) (hobj b) (hobj c) (hmap f) (hmap g) (hmap _) _ _ (hmapComp f g)

/-- The adjoint equivalence with identity components between pseudofunctors with equal
values. -/
def comparisonOfEq : G ≌ H where
  hom := transOfEq hobj hmap hmap₂ hmapId hmapComp
  inv := transOfEq (fun a => (hobj a).symm) (fun f => (hmap f).symm) (fun η => (hmap₂ η).symm)
    (fun a => (hmapId a).symm) (fun f g => (hmapComp f g).symm)
  unit := Pseudofunctor.StrongTrans.isoMk (fun a => unitOfEq (hobj a))
    (fun {a b} f => unitOfEq_natural (hobj a) (hobj b) (hmap f))
  counit := Pseudofunctor.StrongTrans.isoMk (fun a => counitOfEq (hobj a))
    (fun {a b} f => counitOfEq_natural (hobj a) (hobj b) (hmap f))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a =>
    congrArg Iso.hom (leftZigzagIso_unitOfEq (hobj a)))

end BordismPresentation.Universal
