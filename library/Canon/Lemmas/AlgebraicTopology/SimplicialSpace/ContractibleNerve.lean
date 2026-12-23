/-
The completion of the nerve of a preorder all of whose elements are related.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ColumnCompletion
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.PreorderNerve

/-!
# The completion of the nerve of a contractible groupoid

A preorder all of whose elements are related is a groupoid equivalent to a point.  Its nerve is a
Segal space with several objects, which is not complete, and it is not weakly equivalent to the
point; but the two have the same maps in the homotopy category to every complete Segal space, since
every chain of the preorder can be given the same first element.

## Main statements

* `CategoryTheory.NFoldSimplicialObject.bijective_comp_of_forall_le`
-/

universe u

open Opposite Simplicial

namespace CategoryTheory.NFoldSimplicialObject

open SimplicialDiagram CategoryTheory.SimplicialObject
  CategoryTheory.SimplicialObject.preorderNerveSpace

variable (P : Type u) [Preorder P]

/-- The nerve of a preorder, with discrete levels, as a diagram with one simplicial direction. -/
abbrev preorderNerve : SimplicialDiagram.{0, 0, u} (Fin 0 → SimplexCategoryᵒᵖ) :=
  Prod.snd _ _ ⋙ nerve P ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

variable {P} (hP : ∀ a b : P, a ≤ b)

include hP in
/-- If all elements of a preorder are related, every edge of its nerve is invertible. -/
theorem isInvertible_of_forall_le (f : (preorderNerveSpace P) _⦋1⦌) :
    (preorderNerveSpace P).IsInvertible f := by
  have h : ∀ {k : ℕ} (F : Fin (k + 1) → P), Monotone F := fun F _ _ _ => hP _ _
  refine isInvertible_of_faces (g := ofMonotone (h ![(chain f).obj 1, (chain f).obj 0])) ?_ ?_
    (ofMonotone (h ![(chain f).obj 0, (chain f).obj 1, (chain f).obj 0]))
    (ofMonotone (h ![(chain f).obj 1, (chain f).obj 0, (chain f).obj 1])) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals exact ext fun j => by fin_cases j <;> rfl

/-- If all elements of a preorder are related, an element can be put before every chain. -/
def consChain (a : P) : nerve P ⟶ SimplexCategory.consVertex.op ⋙ nerve P where
  app k := TypeCat.ofHom fun v : Fin (k.unop.len + 1) ⥤ P =>
    (Monotone.functor (f := Fin.cons a v.obj) fun _ _ _ => hP _ _ : Fin (k.unop.len + 2) ⥤ P)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun v => ?_
    exact preorderNerveSpace.ext (k := l.unop.len + 1) fun j => by
      induction j using Fin.cases <;> rfl

/-- The nerve maps to its décalage by an element put before every chain. -/
def consVertexSection (a : P) : preorderNerve P ⟶ decalage.obj (preorderNerve P) :=
  Functor.whiskerLeft (Prod.snd _ _)
    (Functor.whiskerRight (consChain hP a) (TopCat.discrete ⋙ TopCat.toDeltaGenerated))

include hP in
/-- **The completion of the nerve of a contractible groupoid is the point.** If all elements of a
preorder are related, maps in the homotopy category from its nerve to an (∞,1)-category are those
from the point. -/
theorem bijective_comp_of_forall_le (a : P)
    (p : (lastDirection 0).functor ⋙ preorderNerve P ⟶
      (Functor.const _).obj (DeltaGenerated.of PUnit.{u + 1}))
    {X : NFoldSimplicialObject 1 DeltaGenerated.{u}} (hX : IsCompleteSegalSpace X) :
    Function.Bijective fun g : (levelwiseWeakEquivalences 1).Q.obj
        ((Functor.const _).obj (DeltaGenerated.of PUnit.{u + 1})) ⟶
          (levelwiseWeakEquivalences 1).Q.obj X =>
      (levelwiseWeakEquivalences 1).Q.map p ≫ g := by
  let q : preorderNerve P ⟶ (Functor.const _).obj (DeltaGenerated.of PUnit.{u + 1}) :=
    { app k := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
      naturality _ _ _ := rfl }
  let t : (Functor.const _).obj (DeltaGenerated.of PUnit.{u + 1}) ⟶ objects.obj (preorderNerve P) :=
    { app k := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _
        (ofMonotone (F := fun _ : Fin 1 => a) fun _ _ _ => le_rfl)))
      naturality _ _ _ := by
        ext
        exact preorderNerveSpace.ext (k := 0) fun _ => rfl }
  refine (congrArg (fun p => Function.Bijective fun g => (levelwiseWeakEquivalences 1).Q.map p ≫ g)
    (?_ : p = Functor.whiskerLeft (lastDirection 0).functor q)).mpr (bijective_comp_of_column
      (consVertexSection hP a) ?_ q t ?_ ?_ (fun _ f => isInvertible_of_forall_le hP f) hX)
  · ext
    rfl
  · ext k : 2
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact preorderNerveSpace.ext (k := k.2.unop.len) fun _ => rfl
  · ext k : 2
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact preorderNerveSpace.ext (k := 0) fun j => by
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  · ext
    rfl

end CategoryTheory.NFoldSimplicialObject
