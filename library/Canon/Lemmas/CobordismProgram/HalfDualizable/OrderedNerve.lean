import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.GammaNerve
import Mathlib.Order.Hom.Order

/-!
# The nerve of a category with ordered hom-sets

A category whose sets of morphisms are partially ordered, compatibly with composition, is a
2-category with at most one 2-morphism between two 1-morphisms and no invertible one other than
the identities.  Its chains of length `b` in the order form a category with the same objects, and
the classification diagrams of these categories, varying with `b`, form a 2-uple simplicial
space: the first index composes 1-morphisms, the second one 2-morphisms.

## Main definitions

* `CobordismProgram.HalfDualizableTarget.OrderedCat`: categories with ordered hom-sets and the
  functors monotone on morphisms.
* `CobordismProgram.HalfDualizableTarget.ChainCat C b`: the category of chains of length `b`.
* `CobordismProgram.HalfDualizableTarget.orderedNerve`: the 2-uple simplicial space, as a functor.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram.HalfDualizableTarget

/-- A small category with partially ordered sets of morphisms and monotone composition. -/
structure OrderedCat : Type 1 where
  /-- The objects. -/
  α : Type
  /-- The category. -/
  [category : SmallCategory α]
  /-- The order between parallel morphisms. -/
  [order : ∀ X Y : α, PartialOrder (X ⟶ Y)]
  /-- Composition is monotone in both morphisms. -/
  comp_le : ∀ {X Y Z : α} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g'

instance (C : OrderedCat) : SmallCategory C.α := C.category

instance (C : OrderedCat) (X Y : C.α) : PartialOrder (X ⟶ Y) := C.order X Y

instance : CoeSort OrderedCat Type where coe C := C.α

namespace OrderedCat

/-- The functors monotone on each set of morphisms. -/
@[ext]
structure Hom (C D : OrderedCat) where
  /-- The functor. -/
  functor : C ⥤ D
  /-- It is monotone on morphisms. -/
  map_le : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → functor.map f ≤ functor.map g

instance : Category OrderedCat where
  Hom := Hom
  id C := ⟨𝟭 C, fun h => h⟩
  comp F G := ⟨F.functor ⋙ G.functor, fun h => G.map_le (F.map_le h)⟩

end OrderedCat

/-- The objects of `C`, with the chains of length `b` of morphisms as morphisms. -/
@[ext]
structure ChainCat (C : OrderedCat) (b : SimplexCategory) where
  /-- The underlying object. -/
  obj : C

variable {C D : OrderedCat} {b b' : SimplexCategory}

instance (C : OrderedCat) (b : SimplexCategory) : SmallCategory (ChainCat C b) where
  Hom X Y := Fin (b.len + 1) →o (X.obj ⟶ Y.obj)
  id X := OrderHom.const _ (𝟙 X.obj)
  comp f g := ⟨fun t => f t ≫ g t, fun _ _ h => C.comp_le (f.mono h) (g.mono h)⟩
  id_comp f := OrderHom.ext _ _ (funext fun t => Category.id_comp (f t))
  comp_id f := OrderHom.ext _ _ (funext fun t => Category.comp_id (f t))
  assoc f g h := OrderHom.ext _ _ (funext fun t => Category.assoc (f t) (g t) (h t))

/-- Chains with the same entries are equal. -/
@[ext]
theorem ChainCat.hom_ext {X Y : ChainCat C b} {f g : X ⟶ Y}
    (h : ∀ t : Fin (b.len + 1), (show Fin (b.len + 1) →o (X.obj ⟶ Y.obj) from f) t =
      (show Fin (b.len + 1) →o (X.obj ⟶ Y.obj) from g) t) : f = g :=
  OrderHom.ext _ _ (funext h)

/-- The entry `t` of the chains, a functor to `C`. -/
def ChainCat.eval (C : OrderedCat) (b : SimplexCategory) (t : Fin (b.len + 1)) :
    ChainCat C b ⥤ C where
  obj X := X.obj
  map f := (show Fin (b.len + 1) →o _ from f) t

/-- Restriction of chains along a map of simplices. -/
def ChainCat.restrict (C : OrderedCat) (θ : b' ⟶ b) : ChainCat C b ⥤ ChainCat C b' where
  obj X := ⟨X.obj⟩
  map f := (show Fin (b.len + 1) →o _ from f).comp θ.toOrderHom

/-- A monotone functor acts on chains entry by entry. -/
def ChainCat.map (F : C ⟶ D) (b : SimplexCategory) : ChainCat C b ⥤ ChainCat D b where
  obj X := ⟨F.functor.obj X.obj⟩
  map f := ⟨fun t => F.functor.map ((show Fin (b.len + 1) →o _ from f) t),
    fun _ _ h => F.map_le ((show Fin (b.len + 1) →o _ from f).mono h)⟩
  map_id _ := OrderHom.ext _ _ (funext fun _ => F.functor.map_id _)
  map_comp _ _ := OrderHom.ext _ _ (funext fun _ => F.functor.map_comp _ _)

/-- The categories of chains of all lengths, as a functor. -/
def chainDiagram : OrderedCat ⥤ (SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}) where
  obj C :=
    { obj b := Cat.of (ChainCat C b.unop)
      map θ := (ChainCat.restrict C θ.unop).toCatHom }
  map F := { app b := (ChainCat.map F b.unop).toCatHom }

/-- The two indices of a multi-index, the second one first. -/
def pairIndex : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op.prod'
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op

/-- The 2-uple simplicial space of a category with ordered hom-sets: at `(a, b)` the nerve of
the groupoid of sequences of `a` composable chains of length `b`. -/
def orderedNerve : OrderedCat ⥤ NUpleSimplicialSpace.{0} 2 :=
  chainDiagram ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj isoNerveFunctor ⋙
    Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj pairIndex

end CobordismProgram.HalfDualizableTarget
