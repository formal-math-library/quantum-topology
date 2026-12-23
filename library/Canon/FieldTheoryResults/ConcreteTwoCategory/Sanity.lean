/-
Tests for the 2-category of categories.
-/
import Canon.Models.FurtherNotions.ConcreteTwoCategory
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Order.Fin.Basic
import Canon.Lemmas.FurtherNotions.StrictPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Tests for the 2-category of categories

The forgetful 2-functor to Mathlib's 2-category of categories is bijective on objects, on morphisms
and on 2-morphisms. A family of isomorphisms is an invertible 2-morphism exactly when it is natural.
In the 2-category with no 2-morphisms but the identities it is one only when it is an identity.
-/

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory.Sanity

universe u v

open CategoryTheory Bicategory FurtherNotions.ConcreteTwoCategory

/-- Every category is an object. -/
theorem exists_cat_obj (C : Type u) [Category.{v} C] :
    ∃ X : cat.{u, v}.Obj, Nonempty (X.carrier ≌ C) :=
  ⟨⟨C, ⟨⟩⟩, ⟨.refl⟩⟩

/-- Every functor is one morphism. -/
theorem existsUnique_cat_hom {X Y : cat.{u, v}.Obj} (F : X.carrier ⥤ Y.carrier) :
    ∃! f : X ⟶ Y, f.toFunctor = F :=
  ⟨⟨F, ⟨⟩⟩, rfl, fun ⟨_, _⟩ h => by cases h; rfl⟩

/-- Not every 2-morphism is invertible: an arrow of an ordered set is a natural transformation of
functors from a point. -/
theorem exists_twoCell_not_isIso : ∃ (X Y : cat.{0, 0}.Obj) (f g : X ⟶ Y)
    (α : f.toFunctor ⟶ g.toFunctor), cat.IsTwoCell f.str g.str α ∧ ¬ IsIso α := by
  let φ : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  refine ⟨⟨Discrete PUnit, ⟨⟩⟩, ⟨Fin 2, ⟨⟩⟩, ⟨(Functor.const _).obj 0, ⟨⟩⟩,
    ⟨(Functor.const _).obj 1, ⟨⟩⟩, (Functor.const _).map φ, trivial, fun h => ?_⟩
  have : IsIso φ := inferInstanceAs (IsIso (((Functor.const (Discrete PUnit.{1})).map φ).app ⟨⟨⟩⟩))
  exact absurd (leOfHom (inv φ)) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- In `cat` a family of isomorphisms is an invertible 2-morphism exactly when it is natural. -/
theorem cat_isTwoIso_iff {X Y : cat.{u, v}.Obj} (f g : X ⟶ Y)
    (φ : ∀ x, Hom.obj f x ≅ Hom.obj g x) :
    IsTwoIso f g φ ↔
      ∀ {x y : X.carrier} (m : x ⟶ y), Hom.map f m ≫ (φ y).hom = (φ x).hom ≫ Hom.map g m := by
  constructor
  · rintro ⟨a, -, h⟩ x y m
    rw [← h x, ← h y]
    exact a.hom.naturality m
  · intro h
    exact ⟨NatIso.ofComponents φ (fun m => h m), trivial, fun x => rfl⟩

/-- A group as a category with one object. -/
def groupObj (G : Type) [Group G] : cat.{0, 0}.Obj := ⟨SingleObj G, ⟨⟩⟩

/-- An element of a group as an isomorphism. -/
def elementIso {G : Type} [Group G] (g : G) : SingleObj.star G ≅ SingleObj.star G where
  hom := g
  inv := g⁻¹
  hom_inv_id := inv_mul_cancel g
  inv_hom_id := mul_inv_cancel g

/-- The invertible 2-morphisms of the identity functor of a group are the central elements. -/
theorem isTwoIso_id_iff {G : Type} [Group G] (g : G) :
    IsTwoIso (𝟙 (groupObj G)) (𝟙 (groupObj G)) (fun _ => elementIso g) ↔ g ∈ Subgroup.center G :=
  (cat_isTwoIso_iff _ _ _).trans
    ⟨fun h => Subgroup.mem_center_iff.2 fun k =>
        (h (x := SingleObj.star G) (y := SingleObj.star G) k).symm,
      fun h _ _ k => (Subgroup.mem_center_iff.1 h k).symm⟩

/-- Categories and functors, with no 2-morphisms but the identities, as a concrete 2-category. -/
def discrete : ConcreteTwoCategory.{0, 0} where
  Str _ := PUnit
  MapStr _ _ _ := PUnit
  IsTwoCell := fun {_ _ _ _ _ _ F G} _ _ α =>
    ∀ x, ∃ h : F.obj x = G.obj x, α.app x = eqToHom h
  idStr _ := ⟨⟩
  compStr _ _ := ⟨⟩
  id_compStr _ := rfl
  compStr_id _ := rfl
  compStr_assoc _ _ _ := rfl
  twoCell_id _ _ := ⟨rfl, rfl⟩
  twoCell_comp h h' x := ⟨(h x).1.trans (h' x).1, by simp [(h x).2, (h' x).2]⟩
  twoCell_inv {_ _ _ _ _ _ _ _ _ _ α} h x :=
    ⟨(h x).1.symm, by rw [← cancel_epi (α.hom.app x), α.hom_inv_id_app, (h x).2]; simp⟩
  twoCell_whiskerLeft := fun {_ _ _ _ _ _ _ _ _ _} _ {_ _ _ _ _} h _ => h _
  twoCell_whiskerRight h H _ x :=
    ⟨congrArg H.obj (h x).1, (congrArg H.map (h x).2).trans (eqToHom_map _ _)⟩
  pullbackStr _ _ := ⟨⟩
  fstStr _ _ := ⟨⟩
  sndStr _ _ := ⟨⟩
  square _ _ := Sigma.ext StrictPullback.π₁_comp_eq HEq.rfl
  liftStr _ _ _ := ⟨⟩
  liftStr_fst _ _ _ := rfl
  liftStr_snd _ _ _ := rfl
  mapStr_ext _ _ := rfl
  twoCell_ext h h' x := ⟨StrictPullback.ext (h x).1 (h' x).1, StrictPullback.hom_ext
    ((h x).2.trans (StrictPullback.eqToHom_fst _).symm)
    ((h' x).2.trans (StrictPullback.eqToHom_snd _).symm)⟩

/-- **An invertible 2-morphism is a 2-morphism**: where the identities are the only ones, a central
element of a group is none, unless it is the unit. -/
theorem discrete_isTwoIso_id_iff {G : Type} [Group G] (g : G) :
    IsTwoIso (𝟙 (⟨SingleObj G, ⟨⟩⟩ : discrete.Obj)) (𝟙 _) (fun _ => elementIso g) ↔ g = 1 := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact (congrArg Iso.hom (h (SingleObj.star G))).symm.trans (ha (SingleObj.star G)).2
  · rintro rfl
    exact ⟨Iso.refl _, discrete.twoCell_id _, fun _ => Iso.ext rfl⟩

section Bicategory

attribute [local instance] bicategory

/-- **The forgetful 2-functor to Mathlib's 2-category of categories is bijective on objects.** -/
theorem forget_cat_obj_bijective : Function.Bijective (forget cat.{u, v}).obj :=
  ⟨fun _ _ h => congrArg (fun C : Cat => (⟨C, ⟨⟩⟩ : cat.Obj)) h, fun C => ⟨⟨C, ⟨⟩⟩, rfl⟩⟩

/-- **It is bijective on morphisms.** -/
theorem forget_cat_map_bijective (X Y : cat.{u, v}.Obj) :
    Function.Bijective ((forget cat).map : (X ⟶ Y) → _) :=
  ⟨fun _ _ h => (existsUnique_cat_hom _).unique (congrArg Cat.Hom.toFunctor h) rfl,
    fun F => ⟨⟨F.toFunctor, ⟨⟩⟩, rfl⟩⟩

/-- **It is bijective on 2-morphisms.** -/
theorem forget_cat_map₂_bijective {X Y : cat.{u, v}.Obj} (f g : X ⟶ Y) :
    Function.Bijective ((forget cat).map₂ : (f ⟶ g) → _) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Cat.Hom₂.toNatTrans h), fun α =>
    ⟨⟨α.toNatTrans, trivial⟩, rfl⟩⟩

end Bicategory

end FieldTheoryResults.ConcreteTwoCategory.Sanity

end
