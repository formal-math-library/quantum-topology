import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Equivalence

/-!
# Composites of families of 1-morphisms

Two functors into categories of composable 1-morphisms have a pointwise composite, which is
associative and unital up to natural isomorphism.  This lets chains of natural isomorphisms
between bendings be written without naturality squares.

## Main definitions and results

* `CategoryTheory.Bicategory.compose`, `composeAssoc`, `composeIdLeft`, `composeIdRight`
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {M : Type u₁} [Category.{v₁} M] {a b c d : B}

/-- The composite of two families of 1-morphisms. -/
def compose (F : M ⥤ (a ⟶ b)) (G : M ⥤ (b ⟶ c)) : M ⥤ (a ⟶ c) where
  obj m := F.obj m ≫ G.obj m
  map η := F.map η ▷ _ ≫ _ ◁ G.map η
  map_id m := by simp
  map_comp η θ := by
    simp only [Functor.map_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]

variable {F F' : M ⥤ (a ⟶ b)} {G G' : M ⥤ (b ⟶ c)}

/-- Isomorphic families have isomorphic composites. -/
def composeCongr (i : F ≅ F') (j : G ≅ G') : compose F G ≅ compose F' G' :=
  NatIso.ofComponents (fun m => whiskerRightIso (i.app m) _ ≪≫ whiskerLeftIso _ (j.app m))
    fun {m m'} η => by
      simp only [compose, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom,
        Category.assoc]
      rw [whisker_exchange_assoc, ← whiskerLeft_comp, j.hom.naturality, whiskerLeft_comp,
        ← comp_whiskerRight_assoc, i.hom.naturality, comp_whiskerRight_assoc,
        whisker_exchange_assoc]

/-- Composition of families is associative. -/
def composeAssoc (F : M ⥤ (a ⟶ b)) (G : M ⥤ (b ⟶ c)) (H : M ⥤ (c ⟶ d)) :
    compose (compose F G) H ≅ compose F (compose G H) :=
  NatIso.ofComponents (fun m => α_ _ _ _) fun {m m'} η => by simp [compose]

/-- Composing with identities on the right changes nothing. -/
def composeIdRight (F : M ⥤ (a ⟶ b)) : compose F ((Functor.const M).obj (𝟙 b)) ≅ F :=
  NatIso.ofComponents (fun m => ρ_ _) fun {m m'} η => by simp [compose]

/-- Composing with identities on the left changes nothing. -/
def composeIdLeft (F : M ⥤ (a ⟶ b)) : compose ((Functor.const M).obj (𝟙 a)) F ≅ F :=
  NatIso.ofComponents (fun m => λ_ _) fun {m m'} η => by simp [compose]

/-- Composition with a constant family on the right is whiskering. -/
def composeConstRight (F : M ⥤ (a ⟶ b)) (g : b ⟶ c) :
    compose F ((Functor.const M).obj g) ≅ F ⋙ (postcomposing a b c).obj g :=
  NatIso.ofComponents (fun m => Iso.refl _) fun {m m'} η => by
    simp only [compose, Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    simp
    rfl

/-- Composition with a constant family on the left is whiskering. -/
def composeConstLeft (f : a ⟶ b) (G : M ⥤ (b ⟶ c)) :
    compose ((Functor.const M).obj f) G ≅ G ⋙ (precomposing a b c).obj f :=
  NatIso.ofComponents (fun m => Iso.refl _) fun {m m'} η => by
    simp only [compose, Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    simp
    rfl

/-- The composite of constant families is constant. -/
def composeConst (f : a ⟶ b) (g : b ⟶ c) :
    compose ((Functor.const M).obj f) ((Functor.const M).obj g) ≅
      (Functor.const M).obj (f ≫ g) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {m m'} η => by simp [compose]

end Bicategory

end CategoryTheory
