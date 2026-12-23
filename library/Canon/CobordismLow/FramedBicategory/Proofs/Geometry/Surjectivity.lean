import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnitors
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.BraidValue
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Surjective
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelValues

/-!
# Surjectivity on closed cells at the model

The braidings of standard circles are values over the braiding. So evaluation in the model
reaches every cell from the identity of the unit into a product of circles of states.

## Main results

* `CobordismLow.FramedModel.surjective_map₂_listHom`: surjectivity.
-/

open CategoryTheory Bicategory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 (pairPoints)
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedModel

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

/-- The braidings of standard circles are values over the braiding. -/
theorem exists_braid_value (x y : ℤ) : ∃ v : (circleTurn x).comp (circleTurn y) ≅
    (circleTurn y).comp (circleTurn x),
    IsClosedValue v.hom ∧
    closedOriented.map v.hom =
      eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
        closedOriented_obj_circleTurn_eq]) ≫ (β_ orientedCircle orientedCircle).hom ≫
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) := by
  have h₀ : BordismPoints.empty.sheet = FramedPoints.empty.sheet.orientation :=
    FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  have h₁ : (pairPoints (1 : ℤˣ)).sheet = pairEnd.sheet.orientation :=
    (show pairPoints (1 : ℤˣ) = pairEnd.orientedPoints from orientedPoints_pairEnd.symm) ▸
      pairEnd.orientation_sheet.symm
  obtain ⟨R₁, hR₁, ⟨k₁⟩⟩ := FramedBordism.exists_underlies_rightUnitor h₀
    (FramedPoints.Bijection.rightUnit FramedPoints.empty).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  obtain ⟨R, hR, ⟨k⟩⟩ := FramedBordism.exists_underlies_rightUnitor h₁
    (FramedPoints.Bijection.rightUnit pairEnd).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  obtain ⟨L, hL, ⟨l⟩⟩ := FramedBordism.exists_underlies_leftUnitor_inv h₁
    (FramedPoints.Bijection.leftUnit pairEnd).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  exact ⟨SymmetricMonoidalBicategory.endUnitBraiding (B := FramedPoints) (circleTurn x)
      (circleTurn y),
    Generation.isListValue_endUnitBraiding model _ circleValue x y,
    (braid_circleTurn x y hR₁ k₁ hR k hL l).orientedEnds_map _⟩

/-- Evaluation reaches every cell from the identity of the unit into a product of circles. -/
theorem surjective_map₂_listHom (l : List ℤ) :
    Function.Surjective ((evalPseudofunctor model).map₂ :
      (𝟙 (unit : FreeFramed.presentation.Free) ⟶ Generation.listHom
        (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) l) → _) := by
  have hv := @fun {P Q R} (x : P ⟶ Q) (y : Q ⟶ R) (hx : IsClosedValue x) (hy : IsClosedValue y) ↦
    (show IsClosedValue (x ≫ y) from
      Generation.IsListValue.comp (listHom_endsFunctor_injective rfl) hx hy)
  have hh := @fun {P P' Q Q'} (x : P ⟶ P') (y : Q ⟶ Q') (hx : IsClosedValue x)
      (hy : IsClosedValue y) ↦
    (show IsClosedValue ((FramedTwoCell.whiskerRight x Q).vcomp (FramedTwoCell.whiskerLeft P' y) :
        P.comp Q ⟶ P'.comp Q') from
      Generation.IsListValue.hcomp hx hy)
  exact surjective_map₂_of_values (evalPseudofunctor model) rfl circleValue
    isListValue_rotation exists_birth_value exists_death_value exists_braid_value
    (fun x y z θ hθ ↦ of_chosen_productCell (fun θ ↦ IsClosedValue θ) hv hh isListValue_rotation
      exists_product_value x y z θ hθ)
    (fun x y z θ hθ ↦ of_chosen_coproductCell (fun θ ↦ IsClosedValue θ) hv hh isListValue_rotation
      exists_coproduct_value x y z θ hθ) (Iso.refl _)

end CobordismLow.FramedModel
