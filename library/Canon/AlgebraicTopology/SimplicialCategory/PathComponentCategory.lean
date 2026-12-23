import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Enriched.Basic

/-!
# The path component category of a simplicial category

For a category `C` enriched over simplicial sets, `pathComponentCategory C` is the ordinary
category on the objects of `C` whose morphisms from `x` to `y` are the path components of the
mapping space from `x` to `y`.
-/

namespace CategoryTheory.SimplicialCategory

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

variable {C : Type u} [EnrichedCategory SSet.{v} C]

/-- Composition in a simplicial category carries a pair of edges of mapping spaces to an edge:
the composites of the two pairs of end points lie in one path component. -/
theorem π₀_mk_eComp_eq {x y z : C} {a a' : (x ⟶[SSet.{v}] y) _⦋0⦌}
    {b b' : (y ⟶[SSet.{v}] z) _⦋0⦌} (e : SSet.Edge a a') (e' : SSet.Edge b b') :
    SSet.π₀.mk ((eComp SSet.{v} x y z).app (op ⦋0⦌) (a, b)) =
      SSet.π₀.mk ((eComp SSet.{v} x y z).app (op ⦋0⦌) (a', b')) :=
  SSet.π₀.sound ((SSet.Edge.mk (X := (x ⟶[SSet.{v}] y) ⊗ (y ⟶[SSet.{v}] z))
    (x₀ := (a, b)) (x₁ := (a', b')) (e.edge, e'.edge)
    (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq)).map (eComp SSet.{v} x y z))

variable (C)

/-- The homotopy category `π₀ C` of a simplicial category `C`, also called its path component
category, as a category structure on the objects of `C`. A morphism from `x` to `y` is a path
component of the mapping space `x ⟶[SSet] y`. The identity of `x` is the component of the
identity vertex, and the composite of the components of a vertex `a` of `x ⟶[SSet] y` and a
vertex `b` of `y ⟶[SSet] z` is the component of their composite in `C`; this does not depend on
the vertices chosen, since composition in `C` carries a pair of edges to an edge.

See more: groth-short-course p.15
See more: groth-short-course p.16
Convention: composition is written in diagrammatic order, as for Mathlib's enriched categories. -/
@[instance_reducible]
def pathComponentCategory : Category.{v} C where
  Hom x y := SSet.π₀ (x ⟶[SSet.{v}] y)
  id x := SSet.π₀.mk ((eId SSet.{v} x).app (op ⦋0⦌) PUnit.unit)
  comp {x y z} f g :=
    SSet.π₀.lift
      (fun a => SSet.π₀.lift
        (fun b => SSet.π₀.mk ((eComp SSet.{v} x y z).app (op ⦋0⦌) (a, b)))
        (fun _ _ e => π₀_mk_eComp_eq (SSet.Edge.id a) e) g)
      (fun _ _ e => by
        induction g using SSet.π₀.rec with
        | mk b => exact π₀_mk_eComp_eq e (SSet.Edge.id b)) f
  id_comp {x y} f := by
    induction f using SSet.π₀.rec with
    | mk a =>
      exact congrArg SSet.π₀.mk
        (congrArg (fun φ : (x ⟶[SSet.{v}] y) ⟶ (x ⟶[SSet.{v}] y) => φ.app (op ⦋0⦌) a)
          (e_id_comp SSet.{v} x y))
  comp_id {x y} f := by
    induction f using SSet.π₀.rec with
    | mk a =>
      exact congrArg SSet.π₀.mk
        (congrArg (fun φ : (x ⟶[SSet.{v}] y) ⟶ (x ⟶[SSet.{v}] y) => φ.app (op ⦋0⦌) a)
          (e_comp_id SSet.{v} x y))
  assoc {w x y z} f g h := by
    induction f using SSet.π₀.rec with
    | mk a =>
      induction g using SSet.π₀.rec with
      | mk b =>
        induction h using SSet.π₀.rec with
        | mk c =>
          exact congrArg SSet.π₀.mk
            (congrArg (fun φ : (w ⟶[SSet.{v}] x) ⊗ ((x ⟶[SSet.{v}] y) ⊗ (y ⟶[SSet.{v}] z)) ⟶
                (w ⟶[SSet.{v}] z) => φ.app (op ⦋0⦌) (a, (b, c)))
              (e_assoc SSet.{v} w x y z))

end CategoryTheory.SimplicialCategory
