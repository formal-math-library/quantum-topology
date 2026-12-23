/-
The shape of the finger move among the bordisms with free boundary.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryTheory

/-!
# Composites through an arc with a free end

A 2-morphism of the bordisms with free boundary is a composite through an arc when it is, up to
paths, the long edge of two 2-morphisms composed along a 1-morphism which is itself a composite
along an object with the half-interval as first factor, the source of the first 2-morphism being
empty.  The values of a boundary theory at such 2-morphisms are absorbed by what absorbs its
value at the point.

## Main definitions

* `HigherFusion.IsArcComposite p`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open CobordismProgram

noncomputable section

namespace HigherFusion

/-- The selection of a vertex of two composable steps in the first direction. -/
abbrev stepVertex (j : Fin 3) : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋2⦌, zeroIndex 1) :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) (fun _ => 𝟙 _) i

/-- The 2-morphism `p` is, up to paths, the long edge of a cell `c` of two steps in the direction
`1` with empty source, whose middle 1-morphism is the long edge of a cell `d` of two steps in
the direction `0` with the half-interval as first edge. -/
def IsArcComposite
    (p : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (c : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj)
    (d : (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋2⦌).Obj),
    SSet.π₀.mk (objMap ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1) c) =
        SSet.π₀.mk p ∧
      (∃ e : (((freeBoundaryBord 2).obj (0 : ℕ)).curry _⦋1⦌).Obj,
        SSet.π₀.mk ((((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌)).map (stepVertex 0).op).app
            (op ⦋0⦌) c) =
          SSet.π₀.mk (objMap ((curryMap ((freeBoundaryBord 2).map
            (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋1⦌)) e)) ∧
      SSet.π₀.mk ((((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌)).map (stepVertex 1).op).app
          (op ⦋0⦌) c) =
        SSet.π₀.mk (objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 1) d) ∧
      SSet.π₀.mk (objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 2) d) =
        SSet.π₀.mk (X := (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).core) (halfInterval 2)

end HigherFusion
