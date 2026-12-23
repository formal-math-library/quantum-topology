import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex

/-!
# Evaluation of powers at vertices

A power of a diagram evaluates at each vertex of the exponent to the diagram, and on maps into the
power this is evaluation of the power of the space of maps.

## Main definitions and results

* `CobordismLow.DimensionOne.evalPower`: evaluation at a vertex.
* `CobordismLow.DimensionOne.postcomp_evalPower`: on spaces of maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MonoidalClosed
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

variable {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0}) {K : SSet.{0}} (k : K _⦋0⦌)

/-- Evaluation of a power at a vertex of the exponent. -/
noncomputable def evalPower : Z ⋙ ihom K ⟶ Z where
  app j := Canon.evalVertex k (Z.obj j)
  naturality i j a := by
    change (ihom K).map (Z.map a) ≫ lift (SSet.const k) (𝟙 _) ≫ _ = _
    rw [Canon.evalVertex, Category.assoc, ← Category.assoc ((ihom K).map _), comp_lift,
      Category.comp_id, SSet.comp_const]
    have e : lift (SSet.const k) ((ihom K).map (Z.map a)) =
        lift (SSet.const k) (𝟙 _) ≫ K ◁ (ihom K).map (Z.map a) := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [e, Category.assoc]
    exact congrArg (_ ≫ ·) ((ihom.ev K).naturality (Z.map a))

/-- Maps into a power, evaluated at a vertex, are the power of the space of maps evaluated
there. -/
theorem postcomp_evalPower (X : J ⥤ SSet.{0}) :
    Canon.mapSpace.postcomp X (evalPower Z k) =
      (powerMapIso Z K X).hom ≫ Canon.evalVertex k (mapSpace X Z) := by
  change _ = powerHomEquiv Z K X _ (𝟙 _) ≫ _
  simp only [powerHomEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Canon.comp_evalVertex,
    uncurry_curry]
  refine Canon.mapSpace.homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
  ext j : 2
  change _ = X.obj j ◁ lift (SSet.const k) (𝟙 _) ≫
      (swapLeft (X.obj j) K (mapSpace X (Z ⋙ ihom K))).hom ≫
    uncurry ((Canon.mapSpace.homEquiv (𝟙 (mapSpace X (Z ⋙ ihom K)))).app j)
  have h : (Canon.mapSpace.homEquiv (Canon.mapSpace.postcomp X (evalPower Z k))).app j =
      (Canon.mapSpace.homEquiv (𝟙 (mapSpace X (Z ⋙ ihom K)))).app j ≫
        Canon.evalVertex k (Z.obj j) := rfl
  rw [h, Canon.comp_evalVertex, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [swapLeft]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]

end CobordismLow.DimensionOne
