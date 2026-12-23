import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The diagram of codiscrete categories on colourings of vertices

The colourings of the vertices of a simplex by two colours, with exactly one arrow between any two,
form a diagram over labelled simplices. Every level is equivalent to a point, so the spine
functors are equivalences, but they are not bijective on objects.

## Main definitions and results

* `CobordismLurie.CodiscreteDiagram.diagram O`: the diagram.
* `CobordismLurie.CodiscreteDiagram.isEquivalence_spine`: its spine functors are equivalences.
* `CobordismLurie.CodiscreteDiagram.not_injective_spine`: at a 0-simplex the spine functor is not
  injective on objects.
-/

open CategoryTheory

namespace CobordismLurie.CodiscreteDiagram

/-- The diagram of codiscrete categories on colourings. -/
def diagram (O : Type) : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0} where
  obj s := Cat.of (Codiscrete (Fin (s.unop.len + 1) → Bool))
  map {s _} f :=
    (Codiscrete.functor fun x : Codiscrete (Fin (s.unop.len + 1) → Bool) =>
      x.as ∘ f.unop.1.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The spine functors of the diagram are equivalences. -/
theorem isEquivalence_spine (O : Type) (s : LabelledSimplex O) :
    (Functor.pi' fun i : Fin s.len =>
      ((diagram O).map (s.spineEdge i).op).toFunctor).IsEquivalence :=
  { faithful := ⟨fun _ => rfl⟩
    full := ⟨fun _ => ⟨(), funext fun _ => rfl⟩⟩
    essSurj := ⟨fun _ => ⟨⟨fun _ => true⟩, ⟨Pi.isoMk fun _ => Codiscrete.iso _ _⟩⟩⟩ }

/-- At a 0-simplex the spine functor sends the two colourings to one object. -/
theorem not_injective_spine {O : Type} (a : O) :
    ¬ Function.Injective (Functor.pi' fun i : Fin (LabelledSimplex.point a).len =>
      ((diagram O).map ((LabelledSimplex.point a).spineEdge i).op).toFunctor).obj := fun h => by
  have e := @h (⟨fun _ => true⟩ : Codiscrete (Fin 1 → Bool)) ⟨fun _ => false⟩
    (funext fun i => i.elim0)
  exact Bool.noConfusion (congrFun (congrArg Codiscrete.as e) 0)

end CobordismLurie.CodiscreteDiagram
