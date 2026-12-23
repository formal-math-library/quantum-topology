import Canon.CategoryTheory.Bicategory.Strict.TwoCategory
import Canon.Lemmas.Bicategory.TwistedNat
import Mathlib.CategoryTheory.Bicategory.CatEnriched
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat

/-!
# Tests for strict 2-categories
-/

namespace CategoryTheory.TwoCategory

universe w v u

open Bicategory

section Laws

variable {C : TwoCategory.{w, v, u}}

/-- The composition of 1-morphisms of a 2-category is strictly associative. -/
theorem comp_assoc {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h = f ≫ g ≫ h :=
  Strict.assoc f g h

/-- The identity 1-morphism of a 2-category is a strict left unit. -/
theorem id_comp_eq {a b : C} (f : a ⟶ b) : 𝟙 a ≫ f = f :=
  Strict.id_comp f

/-- The identity 1-morphism of a 2-category is a strict right unit. -/
theorem comp_id_eq {a b : C} (f : a ⟶ b) : f ≫ 𝟙 b = f :=
  Strict.comp_id f

/-- The horizontal composite of two 2-morphisms. -/
def hcomp {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    f ≫ g ⟶ f' ≫ g' :=
  η ▷ g ≫ f' ◁ θ

/-- Horizontal composition may be computed by whiskering in the other order. -/
theorem hcomp_eq_whiskerLeft_comp_whiskerRight {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') : hcomp η θ = f ◁ θ ≫ η ▷ g' :=
  (whisker_exchange η θ).symm

/-- Horizontal composition preserves identity 2-morphisms. -/
theorem hcomp_id_id {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : hcomp (𝟙 f) (𝟙 g) = 𝟙 (f ≫ g) := by
  simp only [hcomp, id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- The interchange law between vertical and horizontal composition. -/
theorem hcomp_comp {a b c : C} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (η : f ⟶ f')
    (η' : f' ⟶ f'') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    hcomp (η ≫ η') (θ ≫ θ') = hcomp η θ ≫ hcomp η' θ' := by
  simp only [hcomp, comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- Horizontal composition of 2-morphisms is strictly associative. -/
theorem hcomp_assoc {a b c d : C} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (κ : h ⟶ h') :
    hcomp (hcomp η θ) κ =
      eqToHom (Strict.assoc f g h) ≫ hcomp η (hcomp θ κ) ≫ eqToHom (Strict.assoc f' g' h').symm := by
  simp only [hcomp, comp_whiskerRight, whisker_assoc, whiskerRight_comp, comp_whiskerLeft,
    whiskerLeft_comp, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The identity 2-morphism of an identity 1-morphism is a strict left unit for horizontal
composition. -/
theorem id_hcomp {a b : C} {f f' : a ⟶ b} (η : f ⟶ f') :
    hcomp (𝟙 (𝟙 a)) η = eqToHom (Strict.id_comp f) ≫ η ≫ eqToHom (Strict.id_comp f').symm := by
  simp only [hcomp, id_whiskerRight, Category.id_comp, id_whiskerLeft, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]

/-- The identity 2-morphism of an identity 1-morphism is a strict right unit for horizontal
composition. -/
theorem hcomp_id {a b : C} {f f' : a ⟶ b} (η : f ⟶ f') :
    hcomp η (𝟙 (𝟙 b)) = eqToHom (Strict.comp_id f) ≫ η ≫ eqToHom (Strict.comp_id f').symm := by
  simp only [hcomp, whiskerLeft_id, Category.comp_id, whiskerRight_id, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]

end Laws

section Examples

set_option linter.checkUnivs false in
/-- Categories, functors and natural transformations form a 2-category. -/
abbrev cat : TwoCategory :=
  ⟨Cat.{v, u}⟩

/-- In the 2-category of categories the horizontal composite of natural transformations
`α : F ⟶ F'` and `β : G ⟶ G'` has components `G (α X) ≫ β (F' X)`. -/
theorem cat_hcomp_app {A B D : Cat.{v, u}} {F F' : A ⟶ B} {G G' : B ⟶ D} (α : F ⟶ F')
    (β : G ⟶ G') (X : A) :
    (hcomp (C := cat) α β).toNatTrans.app X =
      G.toFunctor.map (α.toNatTrans.app X) ≫ β.toNatTrans.app (F'.toFunctor.obj X) := by
  simp only [hcomp, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app]

/-- A category, with only identity 2-morphisms, is a 2-category. -/
abbrev locallyDiscrete (C : Type u) [Category.{v} C] : TwoCategory :=
  ⟨LocallyDiscrete C⟩

/-- A category enriched in the cartesian monoidal category of categories is a 2-category. -/
abbrev catEnriched (C : Type u) [EnrichedCategory Cat.{w, v} C] : TwoCategory :=
  ⟨CatEnriched C⟩

/-- The one-object bicategory of the monoidal category `TwistedNat`, whose tensor product
`a ⊗ b = 2 * a + b` is not associative, is not the bicategory of any 2-category. -/
theorem not_exists_bicategory_heq_twistedNat :
    ¬ ∃ C : TwoCategory.{0, 0, 0}, ∃ _ : C.Obj = MonoidalSingleObj TwistedNat,
      HEq C.bicategory (instBicategoryMonoidalSingleObj TwistedNat) := by
  rintro ⟨C, h, hb⟩
  cases C with
  | @mk O b s =>
    change O = MonoidalSingleObj TwistedNat at h
    subst h
    obtain rfl : b = instBicategoryMonoidalSingleObj TwistedNat := eq_of_heq hb
    exact TwistedNat.not_strict s

end Examples

end CategoryTheory.TwoCategory
