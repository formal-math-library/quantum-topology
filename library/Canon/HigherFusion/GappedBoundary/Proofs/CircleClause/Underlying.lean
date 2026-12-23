/-
Double loops as morphisms from the unit into the value at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.AdjointComposite
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LoopEquivalence

/-!
# Double loops as morphisms into the value at the bounding circle

The value at the bounding circle lies over the composite `w` of an evaluation with its left
adjoint. The arrows from the identity to `w` are the endomorphisms of the evaluation, which are
those of the identity of the value at the point.

## Main results

* `HigherFusion.nonempty_loops_equivalence_unitHom`: double loops as arrows into the composite.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  TensorCat

noncomputable section

namespace HigherFusion

/-- The double loops at an object of the part over the value at the point form a category
equivalent to the arrows from the identity to an arrow over the value at the bounding circle. -/
theorem nonempty_loops_equivalence_unitHom {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ι : D ⟶ C} (hι : IsFullyDualizablePart ι) {x : (D.obj (1 : ℕ)).Obj}
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hx : LiesOver ι x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    ∃ (u : (D.obj (1 : ℕ)).Obj) (w : ((D.obj (1 : ℕ)).homSpace u u).Obj),
      IsUnitObj D u ∧
      ArrowLiesOver ι w ((symmMonoidalFun.evalAt C (op _) boundingCircle).app (op ⦋0⦌) T) ∧
      Nonempty (hoCat (((D.obj (1 : ℕ)).homSpace x x).homSpace ((D.obj (1 : ℕ)).idHom x)
          ((D.obj (1 : ℕ)).idHom x)) ≌
        hoCat (((D.obj (1 : ℕ)).homSpace u u).homSpace ((D.obj (1 : ℕ)).idHom u) w)) := by
  obtain ⟨hD, T₂, O, a, c, w, hf, hd, hT, hcw, hcomp, hu, hw⟩ :=
    Arm.exists_arrowLiesOver_boundingCircle hι T hx
  obtain ⟨L⟩ := nonempty_loops_equivalence_arrowEnd hD a hf hd (isEquivalentObj_symm hT) a rfl
  obtain ⟨F, hF, -⟩ := exists_unitHom_equivalence_end (hD.2 (1 : ℕ)) hcw hcomp
  exact ⟨_, w, hu, hw, ⟨L.trans F.asEquivalence.symm⟩⟩

end HigherFusion

end
