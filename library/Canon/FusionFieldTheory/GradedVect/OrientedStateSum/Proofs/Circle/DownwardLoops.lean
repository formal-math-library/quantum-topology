/-
The cells of the loops of a family of lifts at the moved points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.PointLoops

/-!
# The loops at moved points

Moved by an automorphism of the framed curves, the values of the lifts still have at the point
edges which are a component equivalence.  So the loops of the family act faithfully by invertible
cells on the edge of its member at every moved point, in particular, along the reversal, at the
downward point.

## Main results

* `FusionFieldTheory.LiftFamily.exists_movedLoops`: **the loops at a moved point.**
-/

open CategoryTheory Simplicial Opposite CobordismLow HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (pointIndex edgePins sourceMark targetMark joinIndex)
open FusionFieldTheory.CircleValue (curves movedCurves movedCurves_head movedCurves_tail
  pinnedValue rowPoint rowTrack modelUnit)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G]

/-- **The loops at a moved point.** When the curves are moved by an automorphism, the edge of the
member at the point has cells along the loops which are invertible, compose as the loops and are
different for different loops; paths in the classes of the loops have the same cells. -/
theorem LiftFamily.exists_movedLoops (hC : IsSymmetricMonoidalComplete C) (F : LiftFamily u p G)
    (r : curves ≅ curves) :
    ∃ (f : (⟨sourceMark (Functor.curry.obj (model C)) (modelUnit p)⟩ :
          LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC)
            ((1 : ℕ) : SegalGamma)) ⟶
        ⟨targetMark (Functor.curry.obj (model C))
          (rowPoint (Functor.whiskerLeft joinIndex r.hom ≫ rowTrack (strictHom u)))⟩)
      (η : G → (f ⟶ f)),
      f.edge = (pinnedValue (movedCurves r.hom _ ≫ F.values)
          (movedCurves_head F.values_head r.hom) (movedCurves_tail F.values_tail r.hom) ≫
            edgePins _ _ _).app (op ⦋0⦌) F.base ∧
        (∀ γ, IsIso (η γ)) ∧ (∀ γ δ, η γ ≫ η δ = η (γ * δ)) ∧ Function.Injective η ∧
        ∀ (γ : G) (Q : Δ[1] ⟶ Codiagonal.lifts (Codiagonal.proj C) (rowsBase u)),
          pathArrow Q = pathArrow (circleProj ≫ F.loop γ) →
          Boundary.IsPathCell (hC := Local.isSymmetricMonoidalComplete_curry_model hC) (η γ)
            (Q ≫ pinnedValue (movedCurves r.hom _ ≫ F.values)
            (movedCurves_head F.values_head r.hom) (movedCurves_tail F.values_tail r.hom) ≫
              edgePins _ _ _) := by
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have : SSet.KanComplex (Codiagonal.lifts (Codiagonal.proj C) (rowsBase u)) :=
    Codiagonal.kanComplex_lifts (Codiagonal.isSymmetricMonoidalComplete_under hC)
      (Codiagonal.isSymmetricMonoidalComplete_base
        (Codiagonal.isSymmetricMonoidalComplete_rowCells hC))
  let τ := pinnedValue (movedCurves r.hom _ ≫ F.values)
    (movedCurves_head F.values_head r.hom) (movedCurves_tail F.values_tail r.hom)
  obtain ⟨η, hη, hmul, hinj, hcell⟩ := Codiagonal.exists_action_of_loops (hC := hM)
    (F.isComponentEquivalence_pinnedValue_moved r) (s := F.base)
    (f := CircleValue.pinnedArr hM (τ.app (op ⦋0⦌) F.base)) rfl
    (fun γ => circleProj ≫ F.loop γ)
    (fun γ i => by
      rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
        (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
        SSet.const_comp, F.loop_base])
    F.loop_mul F.loop_injective
  exact ⟨_, η, rfl, hη, hmul, hinj, fun γ Q hQ => (hcell γ).trans (congrArg (HoArrow.map _)
    (((pathArrow_map _ _).symm.trans (congrArg (HoArrow.map _) hQ.symm)).trans
      (pathArrow_map _ _)))⟩

end FusionFieldTheory
