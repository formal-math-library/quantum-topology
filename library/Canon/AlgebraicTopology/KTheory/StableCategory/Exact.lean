import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient
import Canon.InfinityCat.CardinalFiltered
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Stable ∞-categories with small colimits

Functors that preserve colimits of bounded size, fully faithful functors, cofibres of functors, and
the category of small stable ∞-categories with colimits of less than `κ` simplices.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- Let `κ` be a regular cardinal. A simplicial set `K` is `κ`-filtered when some categorical
equivalence leads from it to a `κ`-filtered infinity-category, so that the property also makes
sense for simplicial sets that are not infinity-categories.

See more: bgt-universal-k-theory p.31
See more: bgt-universal-k-theory p.32
Convention: the infinity-category lives in the universe of `K`. -/
def IsCardinalFilteredShape (κ : Cardinal.{w}) [Fact κ.IsRegular] (K : SSet.{u}) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory) (f : K ⟶ C),
    IsWeakCategoricalEquivalence f ∧ InfinityCat.IsCardinalFiltered κ C

/-- The map `F` sends the colimit cocones under small `κ`-filtered diagrams to colimit cocones. -/
def PreservesCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular] {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    IsCardinalFilteredShape κ K → IsColimitCocone c → MapsToColimit F c

/-- The map `f` is a weak categorical equivalence onto the full subcomplex of the vertices that are
isomorphic, in the homotopy category, to a value of `f`. -/
def IsFullyFaithfulMap {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ f' : A ⟶ fullSubcomplex B (fun b => ∃ a, Nonempty (hoObj (f.app _ a) ≅ hoObj b)),
    f' ≫ Subcomplex.ι _ = f ∧ IsWeakCategoricalEquivalence f'

/-- For each `E` with the property `Obj`, composition with `g` is fully faithful on the homotopy
categories of the functors in `Mor` to `E`, and up to isomorphism its values are the functors on `B`
in `Mor` that send the image of `f` to zero objects. -/
def IsCofiberUniversal (Obj : SSet.{u} → Prop) (Mor : ∀ X Y : SSet.{u}, (X ⟶ Y) → Prop)
    {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∀ E : SSet.{u}, Obj E →
    (∀ G G' : ((ihom C).obj E) _⦋0⦌, Mor _ _ (homOfVertex G) → Mor _ _ (homOfVertex G') →
      Function.Bijective ((hoFunctor.map ((pre g).app E)).toFunctor.map :
        (hoObj G ⟶ hoObj G') → _)) ∧
    ∀ G' : ((ihom B).obj E) _⦋0⦌, Mor _ _ (homOfVertex G') →
      ((∀ a, IsZeroVertex E ((homOfVertex G').app _ (f.app _ a))) ↔ ∃ G,
        Mor _ _ (homOfVertex G) ∧
          Nonempty ((hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G) ≅ hoObj G'))

/-- Every diagram in `X` whose shape has less than `κ` nondegenerate simplices has a colimit. -/
def HasCardinalSmallColimits (κ : Cardinal.{w}) (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (p : K ⟶ X),
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) < Cardinal.lift.{u} κ →
      ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- The map `F` sends the colimit cocones under diagrams with less than `κ` nondegenerate simplices
to colimit cocones. -/
def PreservesCardinalSmallColimits (κ : Cardinal.{w}) {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) < Cardinal.lift.{u} κ →
      IsColimitCocone c → MapsToColimit F c

/-- The stable ∞-categories that are small in the universe `w` and have the colimits of diagrams
with less than `κ` nondegenerate simplices. -/
def CatEx.Obj (κ : Cardinal.{w}) : ObjectProperty SSet.{u} := fun X =>
  IsStableCategory X ∧ (∀ n, Small.{w} (X.obj n)) ∧ HasCardinalSmallColimits κ X

/-- The functors that preserve the colimits of diagrams with less than `κ` nondegenerate simplices.
-/
def CatEx.morphisms (κ : Cardinal.{w}) : MorphismProperty (CatEx.Obj.{w, u} κ).FullSubcategory :=
  fun _ _ f => PreservesCardinalSmallColimits κ f.hom


section Plumbing

instance CatEx.instIsMultiplicative (κ : Cardinal.{w}) :
    (CatEx.morphisms.{w, u} κ).IsMultiplicative where
  id_mem X K p c hK hc := by
    have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
      rintro G rfl; rw [MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ (by simp only [ObjectProperty.FullSubcategory.id_hom])
  comp_mem f g hf hg K p c hK hc := by
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K p c hK hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hg K _ c₁ hK h₁
    rw [ObjectProperty.FullSubcategory.comp_hom, MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

end Plumbing

/-- The category of the small stable ∞-categories with colimits of less than `κ` nondegenerate
simplices and of the functors that preserve them. -/
abbrev CatEx (κ : Cardinal.{w}) : Type (u + 1) := WideSubcategory (CatEx.morphisms.{w, u} κ)

/-- The quasicategory of an object. -/
abbrev CatEx.toQCat {κ : Cardinal.{w}} (X : CatEx.{w, u} κ) : QCat.{u} :=
  ⟨X.obj.obj, X.obj.property.1.quasicategory⟩

/-- The map of quasicategories of a morphism. -/
abbrev CatEx.qmap {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ} (φ : X ⟶ Y) : X.toQCat ⟶ Y.toQCat :=
  ObjectProperty.homMk φ.hom.hom

end SSet
