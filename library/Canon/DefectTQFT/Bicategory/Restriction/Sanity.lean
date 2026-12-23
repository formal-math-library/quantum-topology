/-
Tests for restrictions of pseudofunctors.
-/
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for restrictions of pseudofunctors

* The lift of a pseudofunctor to full sub-bicategories is a restriction of it.
* A restriction has the underlying values of the pseudofunctor on objects, 1-morphisms and
  2-morphisms.
* A pseudofunctor has at most one restriction with given values on objects.
* Agreement on objects is not enough: over one object, a constant pseudofunctor is no restriction of
  the identity. Nor are the change of sign of 2-morphisms, which agrees on 1-morphisms, and a change
  of the comparison cells alone.
-/

namespace DefectTQFT.RestrictionSanity

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {S : Type u₃} {T : Type u₄} {f : S → B} {g : T → C}

/-- The lift to the objects indexed by a family is a restriction. -/
theorem isRestriction_liftInduced (P : Pseudofunctor B C) (h : S → B) :
    IsRestriction (Walls.liftInduced P h) P :=
  Walls.liftInduced_comp_forget P h

/-- The underlying object of a value is the value at the underlying object. -/
theorem obj_eq {L : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g)}
    {P : Pseudofunctor B C} (h : IsRestriction L P) (x : InducedBicategory B f) :
    g (L.obj x) = P.obj (f x) :=
  congrArg (fun G : Pseudofunctor (InducedBicategory B f) C => G.obj x) h

/-- The underlying 1-morphism of a value is the value at the underlying 1-morphism. -/
theorem map_eq {L : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g)}
    {P : Pseudofunctor B C} (h : IsRestriction L P) {x y : InducedBicategory B f} (p : x ⟶ y) :
    HEq (L.map p).hom (P.map p.hom) :=
  have key : ∀ G G' : Pseudofunctor (InducedBicategory B f) C, G = G' →
      HEq (G.map p) (G'.map p) := by
    rintro G G' rfl
    rfl
  key _ _ h

/-- The underlying 2-morphism of a value is the value at the underlying 2-morphism. -/
theorem map₂_eq {L : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g)}
    {P : Pseudofunctor B C} (h : IsRestriction L P) {x y : InducedBicategory B f} {p q : x ⟶ y}
    (η : p ⟶ q) : HEq (L.map₂ η).hom (P.map₂ η.hom) :=
  have key : ∀ G G' : Pseudofunctor (InducedBicategory B f) C, G = G' →
      HEq (G.map₂ η) (G'.map₂ η) := by
    rintro G G' rfl
    rfl
  key _ _ h

/-- A pseudofunctor has at most one restriction with given values on objects. -/
theorem eq_of_isRestriction {L L' : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g)}
    {P : Pseudofunctor B C} (h : IsRestriction L P) (h' : IsRestriction L' P)
    (hobj : L.obj = L'.obj) : L = L' := by
  have key {G G' : Pseudofunctor (InducedBicategory B f) C} (e : G = G') :
      (∀ {x y} (p : x ⟶ y), HEq (G.map p) (G'.map p)) ∧
      (∀ {x y} {p q : x ⟶ y} (η : p ⟶ q), HEq (G.map₂ η) (G'.map₂ η)) ∧
      (∀ x, HEq (G.mapId x).hom (G'.mapId x).hom) ∧
      ∀ {x y z} (p : x ⟶ y) (q : y ⟶ z), HEq (G.mapComp p q).hom (G'.mapComp p q).hom := by
    subst e
    exact ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key (h.trans h'.symm)
  obtain ⟨⟨⟨⟨o, m⟩, m₂⟩, _, _⟩, i, c, _, _, _, _, _⟩ := L
  obtain ⟨⟨⟨⟨_, m'⟩, m₂'⟩, _, _⟩, i', c', _, _, _, _, _⟩ := L'
  cases hobj
  obtain rfl : @m = @m' :=
    funext fun _ => funext fun _ => funext fun p => InducedBicategory.hom_ext (eq_of_heq (h₁ p))
  obtain rfl : @m₂ = @m₂' := funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun η => InducedBicategory.hom₂_ext (eq_of_heq (h₂ η))
  obtain rfl : i = i' := funext fun x => Iso.ext <| InducedBicategory.hom₂_ext <| by
    have h := h₃ x
    exact (Category.comp_id _).symm.trans ((eq_of_heq h).trans (Category.comp_id _))
  obtain rfl : @c = @c' := funext fun _ => funext fun _ => funext fun _ => funext fun p =>
    funext fun q => Iso.ext <| InducedBicategory.hom₂_ext <| by
      have h := h₄ p q
      exact (Category.comp_id _).symm.trans ((eq_of_heq h).trans (Category.comp_id _))
  rfl

/-- The integers with addition, as a category with one object. -/
abbrev One := SingleObj (Multiplicative ℤ)

/-- The identity on the discrete bicategory of that category. -/
abbrev same : Pseudofunctor (LocallyDiscrete One) (LocallyDiscrete One) :=
  (𝟭 One).toPseudofunctor

/-- The constant pseudofunctor there. -/
abbrev constant : Pseudofunctor (LocallyDiscrete One) (LocallyDiscrete One) :=
  ((Functor.const One).obj (SingleObj.star _)).toPseudofunctor

/-- A constant restriction is no restriction of the identity. -/
theorem not_isRestriction_constant :
    ¬ IsRestriction (Walls.liftInduced constant id) same := fun h => by
  have h' := map_eq h (InducedBicategory.mkHom
    (F := (id : LocallyDiscrete One → LocallyDiscrete One))
    (⟨Multiplicative.ofAdd (1 : ℤ)⟩ : (⟨SingleObj.star _⟩ : LocallyDiscrete One) ⟶
      ⟨SingleObj.star _⟩))
  have h'' : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg Discrete.as (eq_of_heq h')
  exact absurd (Multiplicative.ofAdd.injective h'') (by decide)

/-- One object with one 1-morphism and the integers as its 2-morphisms. -/
abbrev Cells := DiscDeloop Unit ℤ

/-- The change of sign of the 2-morphisms. -/
def negate : Pseudofunctor Cells Cells where
  obj a := a
  map p := p
  map₂ x := Neg.neg (α := ℤ) x
  map₂_id _ := neg_zero (G := ℤ)
  map₂_comp x y := neg_add (α := ℤ) x y
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := ((zero_add _).trans (add_zero (_ : ℤ))).symm
  map₂_whisker_right _ _ := ((zero_add _).trans (add_zero (_ : ℤ))).symm
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The change of sign is no restriction of the identity, though both agree on objects and
1-morphisms. -/
theorem not_isRestriction_negate :
    ¬ IsRestriction (Walls.liftInduced negate id) (Pseudofunctor.id Cells) := fun h => by
  have h' := eq_of_heq (map₂_eq h (InducedBicategory.mkHom₂ (F := (id : Cells → Cells))
    (a := ⟨()⟩) (b := ⟨()⟩) (f := 𝟙 _) (g := 𝟙 _) (1 : ℤ)))
  exact absurd (show Neg.neg (α := ℤ) 1 = 1 from h') (by decide)

/-- The identity of objects, 1-morphisms and 2-morphisms, with `1` as comparison of composites and
`-1` as comparison of identities. -/
def shift : Pseudofunctor Cells Cells :=
  have e (x : ℤ) : x = 1 + (x + -1) := by omega
  { obj a := a
    map p := p
    map₂ x := x
    mapId _ := ⟨(-1 : ℤ), (1 : ℤ), rfl, rfl⟩
    mapComp _ _ := ⟨(1 : ℤ), (-1 : ℤ), rfl, rfl⟩
    map₂_whisker_left _ _ _ x := e x
    map₂_whisker_right x _ := e x
    map₂_associator _ _ _ := rfl
    map₂_left_unitor _ := rfl
    map₂_right_unitor _ := rfl }

/-- Other comparison cells do not give a restriction of the identity either. -/
theorem not_isRestriction_shift :
    ¬ IsRestriction (Walls.liftInduced shift id) (Pseudofunctor.id Cells) := fun h => by
  have key : ∀ G G' : Pseudofunctor (InducedBicategory Cells (id : Cells → Cells)) Cells, G = G' →
      HEq (G.mapComp (𝟙 ⟨()⟩) (𝟙 _)).hom (G'.mapComp (𝟙 ⟨()⟩) (𝟙 _)).hom := by
    rintro G G' rfl
    rfl
  exact absurd (show (1 : ℤ) = 0 from eq_of_heq (key _ _ h)) (by decide)

end DefectTQFT.RestrictionSanity
