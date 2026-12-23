/-
The diagram of categories of displayed cells and its space.
-/
import Canon.HigherCat.NUple
import Canon.Lemmas.FurtherProofs.CatC.Displayed
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreNerve

/-!
# Cells given by displayed categories

The displayed categories over `[b]` and `⟨m⟩` with a given condition are the strings of `b`
1-morphisms of a 2-category over `⟨m⟩`: an object over `i` is sent to the morphisms from it to
objects over `j`. A 2-morphism between two strings with the same vertices is a displayed functor
in the other direction that is the identity on the vertices. These categories of strings are
strictly functorial in `b` and `⟨m⟩`, and the nerves of their groupoids of chains form a functor
from Segal's category to 2-uple simplicial spaces.

## Main definitions

* `FurtherProofs.CatC.Condition`: conditions on displayed categories that restrict.
* `FurtherProofs.CatC.Condition.Cell C m P`: the category of strings.
* `FurtherProofs.CatC.Condition.cellDiagram`: the diagram of these categories.
* `FurtherProofs.CatC.columnNerve`, `nerveGamma Q`: the spaces of a simplicial category and of a
  diagram of categories.
-/

open CategoryTheory HigherCat Opposite BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

namespace Displayed

variable {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q]

/-- The part of a displayed category over an element of the preorder. -/
abbrev vertex (i : P) : Displayed m P ⥤ Displayed m (Fin 1) :=
  restrictFunctor (𝟙 m) (OrderHom.const (Fin 1) i)

/-- A displayed functor that is the identity over every element of the preorder. -/
def IsVertical {W W' : Displayed m P} (F : W ⟶ W') : Prop :=
  ∀ i, ∃ e : (vertex i).obj W = (vertex i).obj W', (vertex i).map F = eqToHom e

theorem IsVertical.id (W : Displayed m P) : IsVertical (𝟙 W) :=
  fun _ => ⟨rfl, rfl⟩

theorem IsVertical.comp {W W' W'' : Displayed m P} {F : W ⟶ W'} {G : W' ⟶ W''}
    (hF : IsVertical F) (hG : IsVertical G) : IsVertical (F ≫ G) := fun i => by
  obtain ⟨e, he⟩ := hF i
  obtain ⟨e', he'⟩ := hG i
  exact ⟨e.trans e', by rw [Functor.map_comp, he, he', eqToHom_trans]⟩

theorem IsVertical.restrict {W W' : Displayed m P} {F : W ⟶ W'} (hF : IsVertical F) (f : m ⟶ m')
    (t : Q →o P) : IsVertical ((restrictFunctor f t).map F) := fun i => by
  obtain ⟨e, he⟩ := hF (t i)
  exact ⟨congrArg (restrictFunctor f OrderHom.id).obj e,
    (congrArg (restrictFunctor f OrderHom.id).map he).trans (eqToHom_map _ e)⟩

end Displayed

open Displayed

/-- A condition on displayed categories that passes to restrictions. -/
structure Condition where
  /-- The condition. -/
  prop : ∀ {m : SegalGamma} {P : Type} [Preorder P], Displayed m P → Prop
  /-- It passes to restrictions. -/
  restrict : ∀ {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q] {W : Displayed m P}
    (f : m ⟶ m') (t : Q →o P), prop W → prop (W.restrict f t)

namespace Condition

variable (C : Condition) {m m' m'' : SegalGamma} {P Q R : Type} [Preorder P] [Preorder Q]
  [Preorder R]

/-- The displayed categories with the condition, as strings of 1-morphisms of a 2-category. -/
structure Cell (m : SegalGamma) (P : Type) [Preorder P] where
  /-- The displayed category. -/
  val : Displayed m P
  /-- It satisfies the condition. -/
  property : C.prop val

/-- A 2-morphism between strings with the same vertices is a displayed functor in the other
direction: a transformation `F ⟶ G` turns the morphisms from `G x` into morphisms from `F x`. -/
instance : Category (C.Cell m P) where
  Hom W W' := {F : W'.val ⟶ W.val // IsVertical F}
  id W := ⟨𝟙 W.val, IsVertical.id _⟩
  comp F G := ⟨G.1 ≫ F.1, G.2.comp F.2⟩

/-- Restriction of strings. -/
def restrictCell (f : m ⟶ m') (t : Q →o P) : C.Cell m P ⥤ C.Cell m' Q where
  obj W := ⟨W.val.restrict f t, C.restrict f t W.property⟩
  map F := ⟨(restrictFunctor f t).map F.1, F.2.restrict f t⟩

/-- The strings of 1-morphisms, as a strict diagram of categories. -/
def cellDiagram : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1} where
  obj p := Cat.of (C.Cell p.1 (Fin (p.2.unop.len + 1)))
  map f := (C.restrictCell f.1 f.2.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Condition

universe w

/-- The 2-uple simplicial space of a simplicial category: at `[b]` and `[c]` the nerve of the
groupoid of chains of length `c` in the category at `[b]`. -/
def columnNerve : (SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) ⥤ NUpleSimplicialSpace.{w} 2 where
  obj C := ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ C).prod'
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ coreNerve.{w}
  map φ := Functor.whiskerRight (NatTrans.prod' (Functor.whiskerLeft _ φ) (𝟙 _)) coreNerve.{w}
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial category of strings over a finite pointed set. -/
abbrev column (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}) (m : SegalGamma) :
    SimplexCategoryᵒᵖ ⥤ Cat.{1, 1} :=
  (Functor.curry.obj Q).obj m

/-- The space of a diagram of categories of strings. -/
abbrev nerveGamma (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}) :
    SegalGamma ⥤ NUpleSimplicialSpace.{1} 2 :=
  Functor.curry.obj Q ⋙ columnNerve

end FurtherProofs.CatC
