import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.Algebra.Group.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.ULift

/-!
# Exact functors between infinity-categories

Infinity-categories with finite colimits, with finite products or with splitting idempotents, the
functors that preserve finite colimits, finite limits or finite products, and the ordinary
categories that they form.

Limits in `X` are colimits in the opposite simplicial set `X.op`.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The map `F` is right exact: it carries the colimit cocones of finite diagrams to colimit
cocones. -/
def IsRightExact {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c →
    MapsToColimit F c

/-- The map `F` is left exact: its opposite is right exact, so that `F` preserves the limits of
finite diagrams. -/
def IsLeftExact {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  IsRightExact (opFunctor.map F)

/-- Every diagram in `X` whose shape is a finite simplicial set has a colimit cocone. -/
def HasFiniteColimits (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X), ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- Every finite family of vertices of `X` has a product: a diagram in `X.op` whose shape is a
finite simplicial set of dimension zero has a colimit cocone. -/
def HasFiniteProducts (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] (p : K ⟶ X.op),
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- The map `F` carries the products of finite families of vertices to products. -/
def PreservesFiniteProducts {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] (p : K ⟶ X.op) (c : (coconeSpace p) _⦋0⦌),
    IsColimitCocone c → MapsToColimit (opFunctor.map F) c

/-- Every idempotent of `X` has a colimit.  An idempotent is a diagram whose shape is the nerve of
the category with one object and two morphisms, the identity and `e` with `e ∘ e = e`; this category
is the multiplicative monoid of `ZMod 2`. -/
def IsIdempotentComplete (X : SSet.{u}) : Prop :=
  ∀ p : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) ⟶ X,
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c


/-- The functors that preserve finite products, among all functors between infinity-categories with
finite products. -/
def CatCart.morphisms : MorphismProperty
    (ObjectProperty.FullSubcategory fun X : SSet.{u} => Quasicategory X ∧ HasFiniteProducts X) :=
  fun _ _ f => PreservesFiniteProducts f.hom


section Plumbing

instance : CatCart.morphisms.{u}.IsMultiplicative where
  id_mem X := by
    intro K _ _ p c hc
    have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
      rintro G rfl
      rw [MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ (by
      simp only [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id])
  comp_mem f g hf hg := by
    intro K _ _ p c hc
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hg K _ c₁ h₁
    rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, MapsToColimit,
      ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

end Plumbing

/-- The category of the infinity-categories with finite products and the functors that preserve
finite products. -/
abbrev CatCart : Type (u + 1) := WideSubcategory CatCart.morphisms.{u}

/-- The right exact functors, among all functors between idempotent complete infinity-categories
with finite colimits. -/
def CatStar.morphisms : MorphismProperty (ObjectProperty.FullSubcategory
    fun X : SSet.{u} => Quasicategory X ∧ SSet.IsIdempotentComplete X ∧ HasFiniteColimits X) :=
  fun _ _ f => IsRightExact f.hom


section Plumbing

instance : CatStar.morphisms.{u}.IsMultiplicative where
  id_mem X := by
    intro K _ p c hc
    have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
      rintro G rfl
      rw [MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ (by simp only [ObjectProperty.FullSubcategory.id_hom])
  comp_mem f g hf hg := by
    intro K _ p c hc
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hg K _ c₁ h₁
    rw [ObjectProperty.FullSubcategory.comp_hom, MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

end Plumbing

/-- The category of the idempotent complete infinity-categories with finite colimits and the right
exact functors. -/
abbrev CatStar : Type (u + 1) := WideSubcategory CatStar.morphisms.{u}

/-- A filtered object of `C`: a diagram in `C` whose shape is the ordered set of the integers, so
that the filtration increases. -/
def FilteredObject (C : SSet.{u}) : Type u := nerve (ULift.{u} ℤ) ⟶ C

end SSet
