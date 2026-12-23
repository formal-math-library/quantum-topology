import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Order.Fin.Basic

/-!
# The diagram of the nerve of a preorder of labels

For a preorder on the labels a labelled simplex carries a point when its labels increase and
nothing otherwise. These discrete categories form a diagram over labelled simplices whose spine
functors are equivalences; its bicategory has a 1-morphism from `a` to `b` exactly when `a ≤ b`.

## Main definitions and results

* `CobordismLurie.PreorderNerveDiagram.diagram O`: the diagram.
* `CobordismLurie.PreorderNerveDiagram.isEquivalence_spine`: its spine functors are equivalences.
-/

open CategoryTheory Opposite

namespace CobordismLurie.PreorderNerveDiagram

/-- Two objects of the discrete category of a proposition are equal. -/
theorem obj_ext {p : Prop} (x y : Discrete (PLift p)) : x = y := Subsingleton.elim x y

/-- Two arrows of the discrete category of a proposition are equal. -/
theorem hom_ext {p : Prop} {x y : Discrete (PLift p)} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim f g

variable (O : Type) [Preorder O]

/-- Increasing labels stay increasing along a map of labelled simplices. -/
theorem monotone_vert {s t : LabelledSimplex O} (f : s ⟶ t) (h : Monotone t.vert) :
    Monotone s.vert := fun i j hij => by
  rw [← f.2 i, ← f.2 j]
  exact h (f.1.toOrderHom.monotone hij)

/-- The diagram of the nerve of a preorder. -/
def diagram : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0} where
  obj s := Cat.of (Discrete (PLift (Monotone s.unop.vert)))
  map f := (Discrete.functor fun h =>
    Discrete.mk (PLift.up (monotone_vert O f.unop h.down))).toCatHom
  map_id _ := Cat.Hom.ext
    (CategoryTheory.Functor.ext (fun _ => obj_ext _ _) fun _ _ _ => hom_ext _ _)
  map_comp _ _ := Cat.Hom.ext
    (CategoryTheory.Functor.ext (fun _ => obj_ext _ _) fun _ _ _ => hom_ext _ _)

/-- The spine functors of the diagram are equivalences. -/
theorem isEquivalence_spine (s : LabelledSimplex O) :
    (Functor.pi' fun i : Fin s.len =>
      ((diagram O).map (s.spineEdge i).op).toFunctor).IsEquivalence :=
  { faithful := ⟨fun {p q} => fun {d d'} _ => hom_ext d d'⟩
    full := ⟨fun {p q} v => ⟨Discrete.eqToHom (congrArg Discrete.as (obj_ext p q)),
      funext fun _ => hom_ext _ _⟩⟩
    essSurj := ⟨fun v =>
      ⟨⟨⟨Fin.monotone_iff_le_succ.2 fun k => (v k).as.down (by decide : (0 : Fin 2) ≤ 1)⟩⟩,
        ⟨Pi.isoMk fun _ => eqToIso (obj_ext _ _)⟩⟩⟩ }

variable {O}

/-- An edge carries a point exactly when its labels increase. -/
theorem nonempty_iff (a b : O) :
    Nonempty ((diagram O).obj (op (LabelledSimplex.pair a b))) ↔ a ≤ b :=
  ⟨fun ⟨u⟩ => (u : Discrete (PLift (Monotone ![a, b]))).as.down (Fin.zero_le (1 : Fin 2)),
    fun h => ⟨(⟨⟨Fin.monotone_iff_le_succ.2 fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact h⟩⟩ : Discrete (PLift (Monotone ![a, b])))⟩⟩

end CobordismLurie.PreorderNerveDiagram
