/-
The numbers of the closed surfaces in the reduction along the circle.
-/
import Canon.Lemmas.Bordism.CircleReductionTheory
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Lemmas.Bordism.TorusSum

/-!
# The numbers of a reduction along the circle

A two-dimensional theory takes the closed surface of genus `g` to the counit of the image of the
unit under `g` handles; for the reduction along the circle of a theory on extended surfaces this
is the number of a product of a surface of genus `g` with the circle.

## Main results

* `BordismB.TQFT.circleCounit_handle_pow_eq`
* `BordismB.ExtendedTQFTB.exists_closed_eq_circleCounit_handle_pow`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k] (R : TQFT 1 (ModuleCat.{u} k))

/-- The number of the closed surface with `g` handles. -/
theorem circleCounit_handle_pow_eq (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      (η R.toFunctor).hom ((R.map (closedSurface g)).hom ((ε R.toFunctor).hom (1 : k))) := by
  have h : ∀ g x, (R.map (handlePow g)).hom x = ((R.circleMul ∘ₗ R.circleComul) ^ g) x := by
    intro g
    induction g with
    | zero => intro x; rw [handlePow_zero, R.map_id]; rfl
    | succ g ih =>
      intro x
      have e : R.map handle = (R.map (Hom.mk copants) ≫ δ R.toFunctor circle circle) ≫
          (μ R.toFunctor circle circle ≫ R.map (Hom.mk pants)) := by
        simp only [handle, Functor.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
      rw [handlePow_succ, Functor.map_comp, e, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  rw [← h, closedSurface, Functor.map_comp, Functor.map_comp]
  rfl

end TQFT

namespace ExtendedTQFTB

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V)

/-- The number of the closed surface with `g` handles in the reduction along the circle is the
number of a closed bordism of weight `0` which is its product with the circle. -/
theorem exists_closed_eq_circleCounit_handle_pow (g : ℕ) :
    ∃ (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) (T : Type)
      (_ : TopologicalSpace T), X.weight = 0 ∧ Surface.IsOfType T g 0 0 ∧
      Nonempty (X.toBordismB.carrier ≃ₜ T × Circle) ∧
      Z.circleReductionTQFT.circleCounit (((Z.circleReductionTQFT.circleMul ∘ₗ
          Z.circleReductionTQFT.circleComul) ^ g) (Z.circleReductionTQFT.circleUnit 1)) =
        Z.unit (Z.map X (Z.unit.symm 1)) := by
  obtain ⟨Y, hY⟩ := Hom.exists_rep (closedSurface g)
  refine ⟨CircleChart.empty.bordism CircleChart.empty Y, Y.carrier, inferInstance, rfl,
    isOfType_carrier_of_mk_eq_closedSurface hY, ⟨(CircleBordism.toProd Y).toHomeomorph⟩, ?_⟩
  rw [TQFT.circleCounit_handle_pow_eq, ← hY]
  let o := circleChart (ClosedOrientedManifold.empty 1)
  let X := CircleChart.empty.bordism CircleChart.empty Y
  have h : (Z.circleReductionTQFT.map (Hom.mk Y)).hom
        ((ε Z.circleReductionTQFT.toFunctor).hom (1 : ℂ)) =
      (ε Z.circleReductionTQFT.toFunctor).hom (Z.unit (Z.map X (Z.unit.symm 1))) := by
    change Z.circleMap (Hom.mk Y) o o (Z.circleEquiv CircleChart.empty o (Z.unit.symm 1)) =
      Z.circleEquiv CircleChart.empty o (Z.unit.symm (Z.unit (Z.map X (Z.unit.symm 1))))
    rw [Z.unit.symm_apply_apply, circleEquiv_apply, Z.circleMap_circleMap, circleEquiv_apply,
      ← Z.circleMap_mk (CircleChart.empty.isCircleProduct_bordism CircleChart.empty Y),
      Z.circleMap_circleMap]
    exact congrArg (fun f => Z.circleMap f CircleChart.empty o _)
      ((Category.id_comp _).trans (Category.comp_id (show ClosedOrientedManifold.empty 1 ⟶
        ClosedOrientedManifold.empty 1 from Hom.mk Y)).symm)
  rw [h]
  exact congrArg (fun f => f.hom (Z.unit (Z.map X (Z.unit.symm 1))))
    (Functor.Monoidal.ε_η Z.circleReductionTQFT.toFunctor)

end ExtendedTQFTB

end BordismB
