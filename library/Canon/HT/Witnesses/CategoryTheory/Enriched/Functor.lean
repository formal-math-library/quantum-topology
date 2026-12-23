import Canon.CategoryTheory.Enriched.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe v u₁ u₂

open CategoryTheory MonoidalCategory

namespace HT.Witnesses.CategoryTheory.Enriched.Functor

attribute [local instance] enrichedCategoryTypeOfCategory

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

/-- An ordinary functor as a `Set`-functor (`V = Type v`). -/
def typeFunctor (F : C ⥤ D) : EnrichedFunctor (Type v) C D where
  obj X := F.obj X
  map _ _ := TypeCat.ofHom fun f => F.map f
  map_id X := by ext ⟨⟩; exact F.map_id X
  map_comp X Y Z := by ext ⟨f, g⟩; exact F.map_comp f g

/-- An ordinary natural transformation as a `Set`-natural transformation. -/
def typeNatTrans {F G : EnrichedFunctor (Type v) C D}
    (α : ∀ X : C, (F.obj X : D) ⟶ G.obj X)
    (nat : ∀ {X Y : C} (f : X ⟶ Y),
      (F.map X Y f : F.obj X ⟶ F.obj Y) ≫ α Y = α X ≫ (G.map X Y f : G.obj X ⟶ G.obj Y)) :
    CategoryTheory.VNatTrans F G where
  app X := TypeCat.ofHom fun _ => α X
  naturality X Y := by
    rw [Center.tensorUnit_β]
    ext ⟨⟨⟩, f⟩
    exact nat f

/-- An ordinary adjunction `L ⊣ R` as a `Set`-adjunction of the `Set`-functors, with unit
and counit the ordinary ones. -/
def ofAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    EnrichedAdjunction (typeFunctor L) (typeFunctor R) where
  unit := typeNatTrans (F := EnrichedFunctor.id (Type v) C)
    (G := (typeFunctor L).comp (Type v) (typeFunctor R)) (fun X => adj.unit.app X)
    (fun f => adj.unit.naturality f)
  counit := typeNatTrans (F := (typeFunctor R).comp (Type v) (typeFunctor L))
    (G := EnrichedFunctor.id (Type v) D) (fun X => adj.counit.app X)
    (fun f => adj.counit.naturality f)
  left_triangle c := by
    ext ⟨⟩
    exact adj.left_triangle_components c
  right_triangle d := by
    ext ⟨⟩
    exact adj.right_triangle_components d

/-- Model: the currying (tensor–hom) adjunction `ℕ × - ⊣ (ℕ → -)` on the category of sets, as a
`Set`-adjunction between `Set`-functors of the `Set`-category of sets (Riehl, Categorical homotopy
theory, Definition 3.5.14; the closed-monoidal adjunction `- ⊗ A ⊣ [A, -]`).
Catalogue: ht-def-enriched-adjunction. -/
noncomputable def curry :
    EnrichedAdjunction (typeFunctor (tensorLeft (ℕ : Type)))
      (typeFunctor (coyoneda.obj (Opposite.op (ℕ : Type)))) :=
  ofAdjunction (Types.tensorProductAdjunction ℕ)

end HT.Witnesses.CategoryTheory.Enriched.Functor
