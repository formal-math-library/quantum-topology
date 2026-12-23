/-
Families of singular manifolds from diagrams of their members.
-/
import Canon.Topology.Stratified.Conical.Families

/-!
# Families of singular manifolds from diagrams of their members

Let `I` be a functor to pointed finite sets.  A functor to finite families of singular manifolds
with the index maps of `I` is given by a functor from the category of elements of `I` to singular
manifolds, such that members with one target have disjoint images in it.

## Main definitions and results

* `Checks.CollarAlgebra.Element I`: the elements of `I`.
* `Checks.CollarAlgebra.MemberDiagram I`, `Checks.CollarAlgebra.MemberDiagram.toFam`.
* `Checks.CollarAlgebra.exists_memberDiagram`.
-/

open CategoryTheory Opposite Simplicial Topology Set
open InfinityCat (FinPtd)
open Topology.SnglrFam (HomSimplex)

noncomputable section

namespace Checks.CollarAlgebra

variable {D D' : Type 1} [Category.{0} D] [Category.{0} D']

/-- An element of the functor `I`: a point other than the base point of one of its values. -/
structure Element (I : D ⥤ FinPtd.{1}) : Type 1 where
  /-- The object. -/
  base : D
  /-- The point. -/
  idx : Fin (I.obj base).card

namespace Element

variable (I : D ⥤ FinPtd.{1})

/-- The morphisms of elements are those that carry the point to the point. -/
instance : Category.{0} (Element I) where
  Hom X Y := {f : X.base ⟶ Y.base // I.map f X.idx = some Y.idx}
  id X := ⟨𝟙 _, by rw [I.map_id]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [I.map_comp]
    exact (congrArg (fun o => Option.bind o _) f.2).trans g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The object of an element. -/
def forget : Element I ⥤ D where
  obj X := X.base
  map f := f.1

/-- The elements of a composite map to those of the functor. -/
def map (F : D' ⥤ D) : Element (F ⋙ I) ⥤ Element I where
  obj X := ⟨F.obj X.base, X.idx⟩
  map f := ⟨F.map f.1, f.2⟩
  map_id X := Subtype.ext (F.map_id X.base)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

variable {I}

/-- The morphism of elements given by a morphism that carries a point to a point. -/
abbrev hom {X Y : D} (f : X ⟶ Y) {i : Fin (I.obj X).card} {j : Fin (I.obj Y).card}
    (h : I.map f i = some j) : (⟨X, i⟩ : Element I) ⟶ ⟨Y, j⟩ :=
  ⟨f, h⟩

end Element

/-- A diagram of singular manifolds on the elements of `I`, such that different members of one
family with one target have disjoint images in it. -/
structure MemberDiagram (I : D ⥤ FinPtd.{1}) where
  /-- The diagram. -/
  functor : Element I ⥤ SnglrInfty
  disjoint : ∀ {X Y : D} (f : X ⟶ Y) (i i' : Fin (I.obj X).card) (j : Fin (I.obj Y).card)
    (h : I.map f i = some j) (h' : I.map f i' = some j), i ≠ i' →
      Disjoint (range fun x => (functor.map (Element.hom f h)).1 (0, x))
        (range fun x => (functor.map (Element.hom f h')).1 (0, x))

namespace MemberDiagram

variable {I : D ⥤ FinPtd.{1}} (a : MemberDiagram I)

/-- The embeddings of members depend on the morphism only. -/
theorem map_congr {X Y : D} {f g : X ⟶ Y} (e : f = g) {i : Fin (I.obj X).card}
    {j : Fin (I.obj Y).card} (h : I.map f i = some j) (h' : I.map g i = some j) :
    a.functor.map (Element.hom f h) = a.functor.map (Element.hom g h') := by
  subst e
  rfl

/-- The families of the members of a diagram. -/
def toFam : D ⥤ SnglrFam where
  obj X := ⟨(I.obj X).card, fun i => a.functor.obj ⟨X, i⟩⟩
  map f := ⟨⟨I.map f, fun i j h => a.functor.map (Element.hom f h)⟩,
    fun i i' j h h' hne t => by
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 0 → ℝ) _ _
      exact a.disjoint f i i' j h h' hne⟩
  map_id X := HomSimplex.ext' (I.map_id X) fun i j e e' => by
    obtain rfl : i = j := Option.some_injective _ e'
    exact (a.map_congr rfl e (by rw [I.map_id]; rfl)).trans (a.functor.map_id ⟨X, i⟩)
  map_comp {X Y Z} f g := HomSimplex.ext' (I.map_comp f g) fun i l e e' => by
    obtain ⟨j, hj, hl⟩ := SnglrFam.exists_of_bind_eq (X := ⟨(I.obj X).card, _⟩)
      (f := (_ : HomSimplex _ _ _)) (g := (_ : HomSimplex _ _ _)) e'
    refine Eq.trans ?_ (SnglrFam.compMap_eq _ _ e' hj hl).symm
    exact a.functor.map_comp (Element.hom f hj) (Element.hom g hl)

/-- The diagram restricted along a functor. -/
def comp (F : D' ⥤ D) : MemberDiagram (F ⋙ I) where
  functor := Element.map I F ⋙ a.functor
  disjoint f := a.disjoint (F.map f)

end MemberDiagram

/-- Every functor to families is that of the diagram of its members. -/
theorem exists_memberDiagram {I : D ⥤ FinPtd.{1}} (S : D ⥤ SnglrFam)
    (h : S ⋙ SnglrFam.indexFunctor = I) : ∃ a : MemberDiagram I, a.toFam = S := by
  subst h
  refine ⟨{
    functor :=
      { obj := fun X => (S.obj X.base).mem X.idx
        map := fun {X Y} f => HomSimplex.map (S.map f.1) X.idx Y.idx f.2
        map_id := fun X => ?_
        map_comp := fun {X Y Z} f g => ?_ }
    disjoint := fun {X Y} f i i' j h h' hne =>
      HomSimplex.disjoint (S.map f) i i' j h h' hne 0 }, rfl⟩
  · have key : ∀ (f : S.obj X.base ⟶ S.obj X.base) (_ : f = 𝟙 _)
        (h : HomSimplex.index f X.idx = some X.idx),
        Eq (α := (S.obj X.base).mem X.idx ⟶ (S.obj X.base).mem X.idx)
          (HomSimplex.map f X.idx X.idx h) (𝟙 _) := by
      rintro _ rfl h
      rfl
    exact key _ (S.map_id _) _
  · have key : ∀ (k : S.obj X.base ⟶ S.obj Z.base) (_ : k = S.map f.1 ≫ S.map g.1)
        (h : HomSimplex.index k X.idx = some Z.idx),
        Eq (α := (S.obj X.base).mem X.idx ⟶ (S.obj Z.base).mem Z.idx)
          (HomSimplex.map k X.idx Z.idx h)
          (CategoryStruct.comp (Y := (S.obj Y.base).mem Y.idx)
            (HomSimplex.map (S.map f.1) X.idx Y.idx f.2)
            (HomSimplex.map (S.map g.1) Y.idx Z.idx g.2)) := by
      rintro _ rfl h
      exact SnglrFam.compMap_eq _ _ h f.2 g.2
    exact key _ (S.map_comp _ _) _

end Checks.CollarAlgebra
