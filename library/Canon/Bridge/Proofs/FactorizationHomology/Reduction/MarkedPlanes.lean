/-
Coherent data on marked and unmarked planes from data on planes of a square-zero extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Sides
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.FactorizationHomology.MarkedPointModule

/-!
# Marked planes from a square-zero extension

Forgetting the marks sends families of marked and unmarked planes to families of planes.  When
the values of coherent data of a square-zero extension at covering morphisms of those families are
on the sides of the marks, the data restrict to the two summands, and so give coherent data on
families of unions of marked and unmarked planes.

* `markedForget`: the forgetting of the marks.
* `markedPlanes`: the data on marked and unmarked planes.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

universe w

/-- The forgetting of the marks, on families of planes. -/
def markedForget : PlanesForget coveringClass.{w + 1} markedPiece.{w + 1} where
  map _ _ := ⟨fun f => (famFunctor (hC' := Surface.continuous_comp.{w + 1} false)
      forgetMarksFunctor).map f.1,
    (continuous_famFunctor_map forgetMarksFunctor continuous_val _ _).comp
      continuous_induced_dom⟩
  map_id _ :=
    (famFunctor (hC' := Surface.continuous_comp.{w + 1} false) forgetMarksFunctor).map_id _
  map_comp f g :=
    (famFunctor (hC' := Surface.continuous_comp.{w + 1} false) forgetMarksFunctor).map_comp f.1 g.1
  index_map {m n c d} f := funext fun i => by
    have key : ∀ z : Fam.Component (coveringClass.{w + 1}.pieces markedPiece.{w + 1} c).fam
        (coveringClass.{w + 1}.pieces markedPiece.{w + 1} d).fam i,
        Sum.elim (fun _ => none) (fun p => some p.1)
          (mapComponent (U' := Surface.forget.{w + 1} false)
            (hC' := Surface.continuous_comp.{w + 1} false)
            (hC := MarkedPointSurface.continuous_comp.{w + 1}) forgetMarksFunctor z) =
            Sum.elim (fun _ => none) (fun p => some p.1) z := by
      rintro (z | z) <;> rfl
    exact key (f.1.1 i)

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k}
  {V : PlanesPseudo (SquareZero.pr A M)}
  (hV : (SquareZero.sides A M).IsStable markedForget V)

/-- The data on families of marked and unmarked planes. -/
def markedPlanes :
    PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} (SquareZero.sideValue A M) :=
  Parts.toPieces hV

end FactorizationHomology.Bridge

end
