import Canon.CategoryTheory.Dagger.Cat
import Mathlib.Combinatorics.Quiver.Symmetric

/-!
# The mirror image of a diagram in a dagger category

In the diagrams of a dagger category, read from left to right, the adjoint of a morphism is drawn
as the mirror image of its box, and the adjoint of the morphism drawn by a whole diagram is drawn
by the mirror image of the diagram.

## Main definitions

* `CategoryTheory.DaggerCat.mirror`: the mirror image of a diagram, with the fact that it draws
  the adjoint.
-/

namespace CategoryTheory.DaggerCat

universe v u

variable (D : DaggerCat.{v, u})

/-- A diagram from `A` to `B`: a row of boxes read from left to right, joined by wires that carry
objects. A box from `X` to `Y` is either the box of a morphism `f : X ⟶ Y`, its marked corner at
the upper left (`Sum.inl f`), or the reflected box of a morphism `f : Y ⟶ X`, its marked corner at
the upper right (`Sum.inr f`). -/
abbrev mirror.Diagram (A B : D.Obj) : Type max u v :=
  Quiver.Path (V := Quiver.Symmetrify D.Obj) A B

variable {D}

/-- The morphism that a box stands for: the box of `f` stands for `f`, and the reflected box of
`f` stands for the adjoint of `f`. -/
def mirror.boxValue {X Y : D.Obj} : (X ⟶ Y) ⊕ (Y ⟶ X) → (X ⟶ Y)
  | Sum.inl f => f
  | Sum.inr f => D.adj f

/-- The morphism drawn by a diagram: the composite, from left to right, of the morphisms that
its boxes stand for. -/
def mirror.value {A : D.Obj} : ∀ {B : D.Obj}, mirror.Diagram D A B → (A ⟶ B)
  | _, Quiver.Path.nil => 𝟙 A
  | _, Quiver.Path.cons d e => mirror.value d ≫ mirror.boxValue e

theorem mirror.boxValue_swap {X Y : D.Obj} (e : (X ⟶ Y) ⊕ (Y ⟶ X)) :
    mirror.boxValue e.swap = D.adj (mirror.boxValue e) := by
  cases e with
  | inl f => rfl
  | inr f => exact (D.adj_adj f).symm

theorem mirror.value_comp {A B C : D.Obj} (d : mirror.Diagram D A B) (d' : mirror.Diagram D B C) :
    mirror.value (d.comp d') = mirror.value d ≫ mirror.value d' := by
  induction d' with
  | nil => exact (Category.comp_id _).symm
  | cons d' e ih =>
    change mirror.value (d.comp d') ≫ mirror.boxValue e = _
    rw [ih, Category.assoc]
    rfl

theorem mirror.value_reverse {A B : D.Obj} (d : mirror.Diagram D A B) :
    mirror.value (Quiver.Path.reverse d) = D.adj (mirror.value d) := by
  induction d with
  | nil => exact (D.adj_id A).symm
  | cons d e ih =>
    change mirror.value ((Quiver.Hom.toPath (Sum.swap e)).comp (Quiver.Path.reverse d)) =
      D.adj (mirror.value d ≫ mirror.boxValue e)
    rw [mirror.value_comp, ih, D.adj_comp, ← mirror.boxValue_swap]
    congr 1
    exact Category.id_comp _

variable (D)

/-- The mirror image of a diagram of a dagger category: the row of boxes in the opposite order,
each box swapped for its reflected form (the box of `f` for the reflected box of `f` and back),
so that a diagram from `A` to `B` becomes one from `B` to `A`. It comes with the rule of the
calculus: the mirror image draws the adjoint of the morphism that the diagram draws, where the
reflected box of `f` stands for the adjoint `f†`.

Convention: A box is labelled by the morphism it stands for rather than by a variable, and its
marked corner is kept as the summand it lies in: upper left for `Sum.inl`, upper right for
`Sum.inr`.

See more: standard textbooks -/
def mirror {A B : D.Obj} (d : mirror.Diagram D A B) :
    {d' : mirror.Diagram D B A // mirror.value d' = D.adj (mirror.value d)} :=
  ⟨Quiver.Path.reverse d, mirror.value_reverse d⟩

end CategoryTheory.DaggerCat
