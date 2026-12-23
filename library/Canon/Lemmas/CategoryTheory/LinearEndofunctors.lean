/-
The monoidal category of linear endofunctors of a linear category.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Linear endofunctors

For a `k`-linear category `M` the additive `k`-linear endofunctors form a full subcategory of
`M ⥤ M` that is closed under composition, finite direct sums and retracts. With composition as
tensor product, `F ⊗ G = F ⋙ G`, it is a `k`-linear monoidal category in which tensoring is
bilinear on morphisms.

* `CategoryTheory.linearEndofunctor k M`: the additive linear endofunctors.
* `CategoryTheory.LinearEndofunctor k M`: the full subcategory on them, with its monoidal
  structure, finite biproducts and split idempotents.
-/

namespace CategoryTheory

open Limits MonoidalCategory

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type w) [CommRing k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The additive `k`-linear endofunctors of `M`. -/
def linearEndofunctor : ObjectProperty (M ⥤ M) := fun F => F.Additive ∧ F.Linear k

/-- The category of additive `k`-linear endofunctors of `M`. -/
abbrev LinearEndofunctor : Type _ := (linearEndofunctor k M).FullSubcategory

/-- Identities and composites of additive linear endofunctors are additive and linear. -/
instance linearEndofunctor_isMonoidal : (linearEndofunctor k M).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (𝟭 M).Additive, inferInstanceAs ((𝟭 M).Linear k)⟩
  prop_tensor F G hF hG := by
    have := hF.1; have := hF.2; have := hG.1; have := hG.2
    exact ⟨inferInstanceAs (F ⋙ G).Additive, inferInstanceAs ((F ⋙ G).Linear k)⟩

variable {k M}

instance (F : LinearEndofunctor k M) : F.obj.Additive := F.property.1

instance (F : LinearEndofunctor k M) : F.obj.Linear k := F.property.2

/-- Composition of additive linear endofunctors is additive in each variable on natural
transformations. -/
instance linearEndofunctor_monoidalPreadditive : MonoidalPreadditive (LinearEndofunctor k M) where
  whiskerLeft_zero {F G H} := by
    ext p
    rfl
  zero_whiskerRight {F G H} := by
    ext p
    exact F.obj.map_zero _ _
  whiskerLeft_add {F G H} f g := by
    ext p
    rfl
  add_whiskerRight {F G H} f g := by
    ext p
    exact F.obj.map_add

/-- Composition of additive linear endofunctors is linear in each variable on natural
transformations. -/
instance linearEndofunctor_monoidalLinear : MonoidalLinear k (LinearEndofunctor k M) where
  whiskerLeft_smul F G H r f := by
    ext p
    rfl
  smul_whiskerRight r {G H} f F := by
    ext p
    exact F.obj.map_smul _ _

/-- A retract of an additive linear endofunctor is additive and linear. -/
theorem linearEndofunctor_of_retract {F G : M ⥤ M} (h : linearEndofunctor k M F)
    (i : G ⟶ F) (r : F ⟶ G) (hir : i ≫ r = 𝟙 G) : linearEndofunctor k M G := by
  have := h.1; have := h.2
  have key : ∀ {X Y : M} (f : X ⟶ Y), G.map f = i.app X ≫ F.map f ≫ r.app Y := fun f => by
    rw [← NatTrans.naturality_assoc, ← NatTrans.comp_app, hir, NatTrans.id_app, Category.comp_id]
  exact ⟨⟨fun {X Y f g} => by
      rw [key, key f, key g, F.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩,
    ⟨fun f c => by rw [key, key f, F.map_smul, Linear.smul_comp, Linear.comp_smul]⟩⟩

/-- A direct sum of additive linear endofunctors is additive and linear. -/
theorem linearEndofunctor_biproduct [HasFiniteBiproducts (M ⥤ M)] {n : ℕ}
    (F : Fin n → LinearEndofunctor k M) :
    linearEndofunctor k M (⨁ fun a => (F a).obj) := by
  have key : ∀ {X Y : M} (f : X ⟶ Y), (⨁ fun a => (F a).obj).map f =
      ∑ a, (biproduct.π (fun a => (F a).obj) a).app X ≫ (F a).obj.map f ≫
        (biproduct.ι (fun a => (F a).obj) a).app Y := fun {X Y} f => by
    have h : ∀ a, (biproduct.π (fun a => (F a).obj) a).app X ≫ (F a).obj.map f ≫
        (biproduct.ι (fun a => (F a).obj) a).app Y =
        (biproduct.π (fun a => (F a).obj) a ≫ biproduct.ι (fun a => (F a).obj) a).app X ≫
          (⨁ fun a => (F a).obj).map f := fun a => by
      rw [NatTrans.comp_app, Category.assoc, ← NatTrans.naturality]
    simp only [h]
    rw [← Preadditive.sum_comp, ← NatTrans.app_sum, biproduct.total, NatTrans.id_app,
      Category.id_comp]
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f c => ?_⟩⟩
  · rw [key, key f, key g, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [(F a).obj.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · rw [key, key f]
    refine Eq.trans ?_ (Finset.smul_sum ..).symm
    exact Finset.sum_congr rfl fun a _ => by
      rw [(F a).obj.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- The additive linear endofunctors of a category with finite biproducts have finite
biproducts. -/
instance linearEndofunctor_hasFiniteBiproducts [HasFiniteBiproducts M] :
    HasFiniteBiproducts (LinearEndofunctor k M) := by
  have : HasFiniteProducts (M ⥤ M) := ⟨fun _ => inferInstance⟩
  have : HasFiniteBiproducts (M ⥤ M) := HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  let b : Bicone F :=
    { pt := ⟨⨁ fun a => (F a).obj, linearEndofunctor_biproduct F⟩
      π := fun a => ObjectProperty.homMk (biproduct.π (fun a => (F a).obj) a)
      ι := fun a => ObjectProperty.homMk (biproduct.ι (fun a => (F a).obj) a)
      ι_π := fun a a' => by
        ext1
        dsimp
        rw [biproduct.ι_π]
        split_ifs with h
        · subst h
          rfl
        · rfl }
  refine HasBiproduct.mk ⟨b, isBilimitOfTotal b ?_⟩
  ext1
  refine ((linearEndofunctor k M).ι.map_sum _ _).trans ?_
  exact biproduct.total

/-- Idempotents of additive linear endofunctors split when those of `M` do. -/
instance linearEndofunctor_isIdempotentComplete [IsIdempotentComplete M] :
    IsIdempotentComplete (LinearEndofunctor k M) where
  idempotents_split F e he := by
    obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split F.obj e.hom
      (congrArg (fun φ : F ⟶ F => φ.hom) he)
    exact ⟨⟨G, linearEndofunctor_of_retract F.property i r hir⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk r, ObjectProperty.hom_ext _ hir, ObjectProperty.hom_ext _ hri⟩

end CategoryTheory
