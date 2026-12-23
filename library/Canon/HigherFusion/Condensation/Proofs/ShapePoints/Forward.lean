import Canon.HigherFusion.Condensation.Condenses
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Arrows
import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects

/-!
# The condensation in the presentation of the walking condensation

The presentation of the walking condensation contains a condensation of its object `X` onto its
object `Y`: the triangle, and, one level down, the presentation glued along its long side.

## Main results

* `HigherFusion.Condensation.condenses_condensationShape`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- In the presentation of the walking condensation `X` condenses onto `Y`. -/
theorem condenses_condensationShape : ∀ n,
    Condenses (condensationPresentation.{u} n) (condensationPresentationX n)
        (condensationPresentationY n)
  | 0 => by
    refine ⟨SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ?_ ?_⟩ <;>
      refine Eq.trans ?_ (generatorValue_desc _).symm <;>
      exact SSet.stdSimplex.objEquiv.injective (by decide)
  | n + 1 => by
    let h₀ := map_firstVertex_zero_shapeTriangle.{u} n
    let h₂ := map_firstVertex_two_shapeTriangle.{u} n
    let e := fun v => objMap_shapeInner_suspensionPt.{u} n v
    obtain ⟨c⟩ := condenses_map (suspensionHom (shapeInner n) (e 0) (e 1) ≫
      homTo _ (condensationPresentationY (n + 1)) (condensationPresentationY (n + 1)))
      (condenses_condensationShape n)
    have hX : objMap (suspensionHom (shapeInner n) (e 0) (e 1)) (condensationPresentationX n) =
        strictLongSide (shapeTriangle n) h₀ h₂ :=
      Subtype.ext (congrArg (strictLevel _ 1) (shapeInner_suspendedPoint_X n))
    have hY : objMap (suspensionHom (shapeInner n) (e 0) (e 1)) (condensationPresentationY n) =
        Canon.MultiSimplicialSpace.identity (condensationPresentationY (n + 1)) := by
      refine Eq.trans ?_ (strictArrow_toZero _ ?_ ?_)
      · exact Subtype.ext (congrArg (strictLevel _ 1) (shapeInner_suspendedPoint_Y n))
      all_goals
        change ((condensationPresentation.{u} (n + 1)).map _ ≫
          (condensationPresentation.{u} (n + 1)).map _).app (op ⦋0⦌) _ = _
        rw [← Functor.map_comp, ← op_comp, firstVertex_comp_toZero, op_id,
            CategoryTheory.Functor.map_id]
        rfl
    refine ⟨⟨objMap (triTo _ _ _)
      (strictTriangle (shapeTriangle n) h₀ (map_firstVertex_one_shapeTriangle n) h₂), ?_⟩⟩
    rw [objMap_compComposite_strictTriangle, ← objMap_homTo_identity, ← hX, ← hY]
    exact c

end HigherFusion.Condensation
