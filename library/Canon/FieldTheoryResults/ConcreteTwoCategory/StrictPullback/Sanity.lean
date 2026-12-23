/-
Tests for the strict fibre product of two functors.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.StrictPullback
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Tests for the strict fibre product of two functors

It is the pullback in Mathlib's category of categories. Two points that are isomorphic but distinct
have an empty fibre product.
-/

noncomputable section

namespace FurtherNotions.StrictPullbackTests

universe u v

open CategoryTheory FieldTheoryResults StrictPullback

/-- The point `false` of the codiscrete category on two points. -/
def falsePoint : Discrete PUnit ⥤ Codiscrete Bool := (Functor.const _).obj ⟨false⟩

/-- The point `true` of the codiscrete category on two points. -/
def truePoint : Discrete PUnit ⥤ Codiscrete Bool := (Functor.const _).obj ⟨true⟩

/-- The strict fibre product of two distinct points is empty, although they are isomorphic. -/
theorem strictPullback_points_isEmpty : IsEmpty (StrictPullback falsePoint truePoint) :=
  ⟨fun x => Bool.false_ne_true (congrArg Codiscrete.as x.eq)⟩

/-- The strict fibre product of a point with itself has one object. -/
theorem strictPullback_point_nonempty : Nonempty (StrictPullback falsePoint falsePoint) :=
  ⟨⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, rfl⟩⟩

/-- Over the terminal category the strict fibre product is the product. -/
theorem strictPullback_terminal {A C : Type u} [Category.{v} A] [Category.{v} C]
    (F : A ⥤ Discrete PUnit.{u + 1}) (G : C ⥤ Discrete PUnit.{u + 1}) :
    Function.Bijective (fun x : StrictPullback F G => (x.fst, x.snd)) :=
  ⟨fun _ _ h => StrictPullback.ext (congrArg Prod.fst h) (congrArg Prod.snd h),
    fun p => ⟨⟨p.1, p.2, Subsingleton.elim _ _⟩, rfl⟩⟩

/-- Over an identity functor a pair of morphisms between diagonal pairs is a morphism exactly when
its two members are equal. -/
theorem hom_diagonal_iff {A : Type u} [Category.{v} A] {a b : A} (f g : a ⟶ b) :
    (∃ m : (⟨a, a, rfl⟩ : StrictPullback (𝟭 A) (𝟭 A)) ⟶ ⟨b, b, rfl⟩, m.fst = f ∧ m.snd = g) ↔
      f = g := by
  constructor
  · rintro ⟨m, rfl, rfl⟩
    simpa using m.w
  · rintro rfl
    exact ⟨{ fst := f, snd := f }, rfl, rfl⟩

/-- Over the terminal category every pair of morphisms is a morphism. -/
theorem hom_terminal {A C : Type u} [Category.{v} A] [Category.{v} C]
    (F : A ⥤ Discrete PUnit.{u + 1}) (G : C ⥤ Discrete PUnit.{u + 1}) (x y : StrictPullback F G)
    (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) : ∃! m : x ⟶ y, m.fst = f ∧ m.snd = g :=
  ⟨{ fst := f, snd := g, w := Subsingleton.elim _ _ }, ⟨rfl, rfl⟩,
    fun _ h => StrictPullback.hom_ext h.1 h.2⟩

/-- The two projections agree over the base. -/
theorem projections_comp {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ B) (G : C ⥤ B) : π₁ F G ⋙ F = π₂ F G ⋙ G :=
  CategoryTheory.Functor.ext (fun x => x.eq) fun x y f => by
    change F.map f.fst = eqToHom x.eq ≫ G.map f.snd ≫ eqToHom y.eq.symm
    rw [← Category.assoc, ← f.w, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Two functors that agree over the base are the components of one functor to the strict fibre
product, and of no other. -/
theorem existsUnique_functor {A B C X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Category.{v} X] (F : A ⥤ B) (G : C ⥤ B) (L : X ⥤ A) (M : X ⥤ C) (h : L ⋙ F = M ⋙ G) :
    ∃! J : X ⥤ StrictPullback F G, J ⋙ π₁ F G = L ∧ J ⋙ π₂ F G = M := by
  refine ⟨{
    obj x := ⟨L.obj x, M.obj x, Functor.congr_obj h x⟩
    map {x y} f :=
      { fst := L.map f
        snd := M.map f
        w := by simpa using (Functor.congr_hom h f) =≫ eqToHom (Functor.congr_obj h y) } },
    ⟨rfl, rfl⟩, ?_⟩
  rintro J ⟨rfl, rfl⟩
  rfl

/-- **The strict fibre product is the pullback in Mathlib's category of categories.** -/
theorem isPullback {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ B) (G : C ⥤ B) :
    IsPullback (π₁ F G).toCatHom (π₂ F G).toCatHom F.toCatHom G.toCatHom := by
  refine IsPullback.mk' (Cat.ext (projections_comp F G)) (fun T φ ψ h₁ h₂ => ?_)
    fun T a b h => ?_
  · have h := existsUnique_functor F G (φ.toFunctor ⋙ π₁ F G) (φ.toFunctor ⋙ π₂ F G)
      (congrArg (fun H => φ.toFunctor ⋙ H) (projections_comp F G))
    exact Cat.ext (h.unique ⟨rfl, rfl⟩
      ⟨(congrArg Cat.Hom.toFunctor h₁).symm, (congrArg Cat.Hom.toFunctor h₂).symm⟩)
  · obtain ⟨J, h₁, h₂⟩ := (existsUnique_functor F G a.toFunctor b.toFunctor
      (congrArg Cat.Hom.toFunctor h)).exists
    exact ⟨J.toCatHom, Cat.ext h₁, Cat.ext h₂⟩

end FurtherNotions.StrictPullbackTests

end
