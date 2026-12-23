/-
The idempotent completion of a bicategory: the Karoubi envelopes of its categories of
1-morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The idempotent completion of a bicategory

For a bicategory `B`, the bicategory `LocalIdempotentCompletion B` has the objects of `B`, and
its category of 1-morphisms from `a` to `b` is the Karoubi envelope of the category of
1-morphisms of `B` from `a` to `b`: the 1-morphisms are the pairs of a 1-morphism of `B` and an
idempotent 2-morphism on it. Horizontal composition is that of `B` on the 1-morphisms and on
the idempotents (`hcomp₂`), and the associators and unitors are those of `B`, composed with the
idempotents. In it every idempotent 2-morphism splits.
-/

namespace CategoryTheory.Bicategory

open Idempotents

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The horizontal composite of two 2-morphisms `η : f ⟶ f'` and `θ : g ⟶ g'` between composable
1-morphisms: the 2-morphism `η ▷ g ≫ f' ◁ θ` from `f ≫ g` to `f' ≫ g'`. -/
def hcomp₂ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    f ≫ g ⟶ f' ≫ g' :=
  η ▷ g ≫ f' ◁ θ

section Plumbing

variable {a b c d e : B}

/-- The interchange law: horizontal composition is compatible with vertical composition. -/
@[reassoc (attr := simp)]
theorem hcomp₂_comp_hcomp₂ {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') : hcomp₂ η θ ≫ hcomp₂ η' θ' = hcomp₂ (η ≫ η') (θ ≫ θ') := by
  simp only [hcomp₂, Category.assoc, whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp]

/-- The horizontal composite of two identity 2-morphisms is the identity. -/
@[simp]
theorem hcomp₂_id (f : a ⟶ b) (g : b ⟶ c) : hcomp₂ (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) := by
  simp only [hcomp₂, id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- Horizontal composition with the identity of an identity 1-morphism on the left is
conjugation by the left unitors. -/
@[simp]
theorem id_hcomp₂ {g g' : a ⟶ b} (θ : g ⟶ g') :
    hcomp₂ (𝟙 (𝟙 a)) θ = (λ_ g).hom ≫ θ ≫ (λ_ g').inv := by
  simp only [hcomp₂, id_whiskerRight, id_whiskerLeft, Category.id_comp]

/-- Horizontal composition with the identity of an identity 1-morphism on the right is
conjugation by the right unitors. -/
@[simp]
theorem hcomp₂_id_unit {f f' : a ⟶ b} (η : f ⟶ f') :
    hcomp₂ η (𝟙 (𝟙 b)) = (ρ_ f).hom ≫ η ≫ (ρ_ f').inv := by
  simp only [hcomp₂, whiskerRight_id, whiskerLeft_id, Category.comp_id]

/-- The associator is natural for horizontal composites. -/
@[reassoc (attr := simp)]
theorem associator_hom_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (ι : h ⟶ h') :
    (α_ f g h).hom ≫ hcomp₂ η (hcomp₂ θ ι) = hcomp₂ (hcomp₂ η θ) ι ≫ (α_ f' g' h').hom := by
  simp only [hcomp₂, whiskerRight_comp, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
      comp_whiskerRight, whisker_assoc, comp_whiskerLeft, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- The inverse of the associator is natural for horizontal composites. -/
@[reassoc (attr := simp)]
theorem associator_inv_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (ι : h ⟶ h') :
    (α_ f g h).inv ≫ hcomp₂ (hcomp₂ η θ) ι = hcomp₂ η (hcomp₂ θ ι) ≫ (α_ f' g' h').inv := by
  simp only [hcomp₂, comp_whiskerRight, whisker_assoc, comp_whiskerLeft, Category.assoc,
      Iso.inv_hom_id_assoc, whiskerRight_comp, whiskerLeft_comp]

/-- The associator whiskered on the right is natural for horizontal composites. -/
@[reassoc (attr := simp)]
theorem associator_hom_whiskerRight_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    {k k' : d ⟶ e} (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') (κ : k ⟶ k') :
    (α_ f g h).hom ▷ k ≫ hcomp₂ (hcomp₂ η (hcomp₂ θ ι)) κ =
      hcomp₂ (hcomp₂ (hcomp₂ η θ) ι) κ ≫ (α_ f' g' h').hom ▷ k' := by
  simp only [hcomp₂]; bicategory

/-- The associator whiskered on the left is natural for horizontal composites. -/
@[reassoc]
theorem whiskerLeft_associator_hom_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    {k k' : d ⟶ e} (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') (κ : k ⟶ k') :
    f ◁ (α_ g h k).hom ≫ hcomp₂ η (hcomp₂ θ (hcomp₂ ι κ)) =
      hcomp₂ η (hcomp₂ (hcomp₂ θ ι) κ) ≫ f' ◁ (α_ g' h' k').hom := by
  simp only [hcomp₂]; bicategory

/-- A vertical composite in the first argument of a horizontal composite splits off a
whiskering. -/
theorem hcomp₂_comp_left {f f' f'' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') : hcomp₂ (η ≫ η') θ = hcomp₂ η θ ≫ η' ▷ g' := by
  simp only [hcomp₂, comp_whiskerRight, Category.assoc, whisker_exchange]

/-- A vertical composite in the second argument of a horizontal composite splits off a
whiskering. -/
theorem hcomp₂_comp_right {f f' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') : hcomp₂ η (θ ≫ θ') = hcomp₂ η θ ≫ f' ◁ θ' := by
  simp only [hcomp₂, whiskerLeft_comp, Category.assoc]

/-- The triangle identity for horizontal composites through an identity 1-morphism. -/
@[reassoc]
theorem triangle_hcomp₂ {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')
    (η' : f' ⟶ f'') (θ' : g' ⟶ g'') :
    hcomp₂ ((ρ_ f).hom ≫ η ≫ (ρ_ f').inv) θ ≫ (α_ f' (𝟙 b) g').hom ≫
        hcomp₂ η' ((λ_ g').hom ≫ θ') = hcomp₂ ((ρ_ f).hom ≫ η ≫ η') (θ ≫ θ') := by
  have h₁ : hcomp₂ η' ((λ_ g').hom ≫ θ') = f' ◁ (λ_ g').hom ≫ hcomp₂ η' θ' := by
    simp only [hcomp₂, whiskerLeft_comp, whisker_exchange_assoc]
  have h₂ : hcomp₂ (hcomp₂ η (𝟙 (𝟙 b))) θ ≫ (α_ f' (𝟙 b) g').hom ≫ f' ◁ (λ_ g').hom =
      (ρ_ f).hom ▷ g ≫ hcomp₂ η θ := by
    simp only [hcomp₂]; bicategory
  rw [← hcomp₂_id_unit, h₁, reassoc_of% h₂, hcomp₂_comp_hcomp₂]
  simp only [hcomp₂, comp_whiskerRight, Category.assoc]

/-- The triangle identity for the horizontal composite of two idempotent 2-morphisms through an
identity 1-morphism. -/
theorem triangle_hcomp₂_of_idem {f : a ⟶ b} {g : b ⟶ c} (η : f ⟶ f) (θ : g ⟶ g)
    (hη : η ≫ η = η) (hθ : θ ≫ θ = θ) :
    (hcomp₂ (hcomp₂ η (𝟙 (𝟙 b))) θ ≫ (α_ f (𝟙 b) g).hom) ≫ hcomp₂ η ((λ_ g).hom ≫ θ) =
      hcomp₂ ((ρ_ f).hom ≫ η) θ := by
  rw [hcomp₂_id_unit, Category.assoc, triangle_hcomp₂, hη, hθ]

end Plumbing

/-- The composite of two 1-morphisms of the idempotent completion: the composite `P.X ≫ Q.X` of
the underlying 1-morphisms, with the horizontal composite of the two idempotents. -/
def karoubiHComp {a b c : B} (P : Karoubi (a ⟶ b)) (Q : Karoubi (b ⟶ c)) : Karoubi (a ⟶ c) where
  X := P.X ≫ Q.X
  p := hcomp₂ P.p Q.p
  idem := by simp only [hcomp₂_comp_hcomp₂, Karoubi.idem]

/-- The objects of the idempotent completion of a bicategory `B`: the objects of `B`. The
bicategory structure is `LocalIdempotentCompletion.bicategory`. -/
def LocalIdempotentCompletion (B : Type u) : Type u := B

namespace LocalIdempotentCompletion

/-- The object of `B` that an object of the idempotent completion of `B` is. -/
def as (a : LocalIdempotentCompletion B) : B := a

end LocalIdempotentCompletion

open LocalIdempotentCompletion in
/-- The idempotent completion of a bicategory `B`: the bicategory with the objects of `B` in
which the category of 1-morphisms from `a` to `b` is the Karoubi envelope of the category of
1-morphisms of `B` from `a` to `b`.

A 1-morphism is a 1-morphism `f` of `B` with an idempotent 2-morphism `e : f ⟶ f`. A 2-morphism
from `(f, e)` to `(f', e')` is a 2-morphism `φ : f ⟶ f'` of `B` with `e ≫ φ ≫ e' = φ`; vertical
composition is that of `B`, and the identity 2-morphism of `(f, e)` is `e`. The identity
1-morphism of `a` is `(𝟙 a, 𝟙)`. The composite of `(f, e)` and `(g, e')` is `f ≫ g` with the
horizontal composite `e ▷ g ≫ f ◁ e'` of the idempotents, and 2-morphisms are whiskered by
composing them horizontally with the idempotent of the 1-morphism. The associators and the
unitors are those of `B`, composed with the idempotents.

See more: muger-subfactors-categories-i p.6
Convention: composition is written in diagrammatic order, so that `f ≫ g` is the composite that the source writes `g ∘ f`; the condition `e ≫ φ ≫ e' = φ` on a 2-morphism is that of Mathlib's `Karoubi` and is equivalent to `e ≫ φ = φ = φ ≫ e'`. -/
instance LocalIdempotentCompletion.bicategory :
    Bicategory.{w, max v w} (LocalIdempotentCompletion B) where
  Hom a b := Karoubi (as a ⟶ as b)
  id a := (toKaroubi (as a ⟶ as a)).obj (𝟙 (as a))
  comp P Q := karoubiHComp P Q
  homCategory _ _ := inferInstance
  whiskerLeft P _ _ φ := ⟨hcomp₂ P.p φ.f, by simp only [karoubiHComp, hcomp₂_comp_hcomp₂,
      Karoubi.idem, Karoubi.comp_p, Karoubi.p_comp]⟩
  whiskerRight φ Q := ⟨hcomp₂ φ.f Q.p, by simp only [karoubiHComp, hcomp₂_comp_hcomp₂,
      Karoubi.comp_p, Karoubi.idem, Karoubi.p_comp]⟩
  associator P Q R :=
    { hom := ⟨hcomp₂ (hcomp₂ P.p Q.p) R.p ≫ (α_ P.X Q.X R.X).hom, by simp only [karoubiHComp,
        Category.assoc, associator_hom_hcomp₂, hcomp₂_comp_hcomp₂_assoc, hcomp₂_comp_hcomp₂,
        Karoubi.idem]⟩
      inv := ⟨hcomp₂ P.p (hcomp₂ Q.p R.p) ≫ (α_ P.X Q.X R.X).inv, by simp only [karoubiHComp,
          Category.assoc, associator_inv_hcomp₂, hcomp₂_comp_hcomp₂_assoc, Karoubi.idem,
          hcomp₂_comp_hcomp₂]⟩
      hom_inv_id := by ext; simp only [karoubiHComp, Karoubi.comp_f, Category.assoc,
          associator_hom_hcomp₂_assoc, Iso.hom_inv_id, Category.comp_id, hcomp₂_comp_hcomp₂,
          Karoubi.idem, Karoubi.id_f]
      inv_hom_id := by ext; simp only [karoubiHComp, Karoubi.comp_f, Category.assoc,
          associator_inv_hcomp₂_assoc, Iso.inv_hom_id, Category.comp_id, hcomp₂_comp_hcomp₂,
          Karoubi.idem, Karoubi.id_f] }
  leftUnitor P :=
    { hom := ⟨(λ_ P.X).hom ≫ P.p, by simp only [karoubiHComp, toKaroubi_obj_X,
        toKaroubi_obj_p, id_hcomp₂, Category.assoc, Karoubi.idem, Iso.inv_hom_id_assoc]⟩
      inv := ⟨P.p ≫ (λ_ P.X).inv, by simp only [karoubiHComp, toKaroubi_obj_X,
          toKaroubi_obj_p, id_hcomp₂, Category.assoc, Iso.inv_hom_id_assoc, Karoubi.idem_assoc]⟩
      hom_inv_id := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
          Karoubi.comp_f, Category.assoc, Karoubi.idem_assoc, Karoubi.id_f, id_hcomp₂]
      inv_hom_id := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
          Karoubi.comp_f, Category.assoc, Iso.inv_hom_id_assoc, Karoubi.idem, Karoubi.id_f] }
  rightUnitor P :=
    { hom := ⟨(ρ_ P.X).hom ≫ P.p, by simp only [karoubiHComp, toKaroubi_obj_X,
        toKaroubi_obj_p, hcomp₂_id_unit, Category.assoc, Karoubi.idem, Iso.inv_hom_id_assoc]⟩
      inv := ⟨P.p ≫ (ρ_ P.X).inv, by simp only [karoubiHComp, toKaroubi_obj_X,
          toKaroubi_obj_p, hcomp₂_id_unit, Category.assoc, Iso.inv_hom_id_assoc,
          Karoubi.idem_assoc]⟩
      hom_inv_id := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
          Karoubi.comp_f, Category.assoc, Karoubi.idem_assoc, Karoubi.id_f, hcomp₂_id_unit]
      inv_hom_id := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
          Karoubi.comp_f, Category.assoc, Iso.inv_hom_id_assoc, Karoubi.idem, Karoubi.id_f] }
  whiskerLeft_id _ _ := by ext; simp only [karoubiHComp, Karoubi.id_f]
  whiskerLeft_comp _ _ _ _ _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f,
      hcomp₂_comp_hcomp₂, Karoubi.idem]
  id_whiskerLeft _ := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
      id_hcomp₂, Karoubi.comp_f, Karoubi.comp_p_assoc, Category.assoc, Karoubi.p_comp_assoc]
  comp_whiskerLeft _ _ _ _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f,
      hcomp₂_comp_hcomp₂_assoc, Karoubi.idem, hcomp₂_comp_hcomp₂, Karoubi.comp_p, Category.assoc,
      associator_hom_hcomp₂_assoc, Iso.hom_inv_id, Category.comp_id, Karoubi.p_comp]
  id_whiskerRight _ _ := by ext; simp only [karoubiHComp, Karoubi.id_f]
  comp_whiskerRight _ _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f, hcomp₂_comp_hcomp₂,
      Karoubi.idem]
  whiskerRight_id _ := by ext; simp only [karoubiHComp, toKaroubi_obj_X, toKaroubi_obj_p,
      hcomp₂_id_unit, Karoubi.comp_f, Karoubi.comp_p_assoc, Category.assoc, Karoubi.p_comp_assoc]
  whiskerRight_comp _ _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f,
      hcomp₂_comp_hcomp₂_assoc, hcomp₂_comp_hcomp₂, Karoubi.comp_p, Karoubi.idem, Category.assoc,
      associator_inv_hcomp₂_assoc, Iso.inv_hom_id, Category.comp_id, Karoubi.p_comp]
  whisker_assoc _ _ _ _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f,
      hcomp₂_comp_hcomp₂_assoc, Karoubi.idem, hcomp₂_comp_hcomp₂, Karoubi.comp_p, Category.assoc,
      associator_hom_hcomp₂_assoc, Iso.hom_inv_id, Category.comp_id, Karoubi.p_comp]
  whisker_exchange _ _ := by ext; simp only [karoubiHComp, Karoubi.comp_f, hcomp₂_comp_hcomp₂,
      Karoubi.p_comp, Karoubi.comp_p]
  pentagon _ _ _ _ := by ext; simp only [karoubiHComp, hcomp₂_comp_left, hcomp₂_comp_right,
      Karoubi.comp_f, Category.assoc, associator_hom_hcomp₂_assoc, hcomp₂_comp_hcomp₂_assoc,
      hcomp₂_comp_hcomp₂, Karoubi.idem, associator_hom_whiskerRight_hcomp₂_assoc, pentagon]
  triangle P Q := by ext; exact triangle_hcomp₂_of_idem P.p Q.p P.idem Q.idem

namespace LocalIdempotentCompletion

variable {a b c : LocalIdempotentCompletion B}

/-- The identity 1-morphism of the idempotent completion is the identity 1-morphism of `B`. -/
@[simp]
theorem id_X (a : LocalIdempotentCompletion B) : (𝟙 a : a ⟶ a).X = 𝟙 a.as :=
  rfl

/-- The idempotent of the identity 1-morphism of the idempotent completion is the identity. -/
@[simp]
theorem id_p (a : LocalIdempotentCompletion B) : (𝟙 a : a ⟶ a).p = 𝟙 (𝟙 a.as) :=
  rfl

/-- The composite of two 1-morphisms of the idempotent completion is the composite in `B`. -/
@[simp]
theorem comp_X (P : a ⟶ b) (Q : b ⟶ c) : (P ≫ Q).X = P.X ≫ Q.X :=
  rfl

/-- The idempotent of a composite is the horizontal composite of the idempotents. -/
@[simp]
theorem comp_p (P : a ⟶ b) (Q : b ⟶ c) : (P ≫ Q).p = hcomp₂ P.p Q.p :=
  rfl

/-- Whiskering on the left is horizontal composition with the idempotent. -/
@[simp]
theorem whiskerLeft_f (P : a ⟶ b) {Q Q' : b ⟶ c} (φ : Q ⟶ Q') : (P ◁ φ).f = hcomp₂ P.p φ.f :=
  rfl

/-- Whiskering on the right is horizontal composition with the idempotent. -/
@[simp]
theorem whiskerRight_f {P P' : a ⟶ b} (φ : P ⟶ P') (Q : b ⟶ c) : (φ ▷ Q).f = hcomp₂ φ.f Q.p :=
  rfl

/-- The left unitor of the idempotent completion is the left unitor of `B` followed by the
idempotent. -/
@[simp]
theorem leftUnitor_hom_f (P : a ⟶ b) : (λ_ P).hom.f = (λ_ P.X).hom ≫ P.p :=
  rfl

/-- The right unitor of the idempotent completion is the right unitor of `B` followed by the
idempotent. -/
@[simp]
theorem rightUnitor_hom_f (P : a ⟶ b) : (ρ_ P).hom.f = (ρ_ P.X).hom ≫ P.p :=
  rfl

/-- The associator of the idempotent completion is the horizontal composite of the three
idempotents followed by the associator of `B`. -/
@[simp]
theorem associator_hom_f {d : LocalIdempotentCompletion B} (P : a ⟶ b) (Q : b ⟶ c) (R : c ⟶ d) :
    (α_ P Q R).hom.f = hcomp₂ (hcomp₂ P.p Q.p) R.p ≫ (α_ P.X Q.X R.X).hom :=
  rfl

/-- Every idempotent 2-morphism of the idempotent completion splits. -/
instance isIdempotentComplete (a b : LocalIdempotentCompletion B) :
    IsIdempotentComplete (a ⟶ b) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi (a.as ⟶ b.as)))

end LocalIdempotentCompletion

end CategoryTheory.Bicategory
