/-
Vertices of curried families and the cut in the middle of the cut circle.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleMonodromy
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyRestriction
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx

/-!
# The middle cut

The cut in the middle of the cut circle of the selected boundary is in the component of the middle
corner of the circle, and in a power by parameters the values of a family are the values of the
family of its vertices.

## Main results

* `FusionFieldTheory.Extension.curry_app_vertex`: vertices of curried maps.
* `FusionFieldTheory.Extension.π₀_mk_middleCut`: **the component of the middle cut.**
* `FusionFieldTheory.Extension.shiftedValue_familyHom`: values of a family in a power.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned pinnedMap
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CircleValue (shiftedValue familyAt)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {S : SSet.{0}}

/-- The image of a vertex under a curried map is the vertex of the map at it. -/
theorem curry_app_vertex {X Z : SSet.{0}} (f : S ⊗ X ⟶ Z) (x : X _⦋0⦌) :
    (curry f).app (op ⦋0⦌) x = Canon.ihomVertex (lift (𝟙 S) (SSet.const x) ≫ f) := by
  obtain ⟨g, rfl⟩ := (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).surjective x
  rw [← SSet.yonedaEquiv_comp, Canon.ihomVertex, ← curry_natural_left]
  refine congrArg (SSet.yonedaEquiv ∘ curry) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
  exact (congrArg (snd S Δ[0] ≫ ·)
    (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const (SSet.yonedaEquiv g)).symm)).trans
      (SSet.comp_const _ _)

variable {X : Local.Diagram 2} {M : Local.Diagram 2}
  (W : X ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ M)

/-- The values of a family in the power by its parameters are its values. -/
theorem shiftedValue_familyHom (r : ℕ) (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    (shiftedValue (M := M ⋙ ihom S) (familyHom W (𝟙 S)) r 0 0).app (op ⦋0⦌) q =
      Canon.ihomVertex (familyAt W r q) := by
  change (curry _ ≫ (ihom S).map _).app (op ⦋0⦌) q = _
  rw [← curry_natural_right, curry_app_vertex]
  refine congrArg Canon.ihomVertex ?_
  simp only [Category.assoc, whiskerLeft_id, Category.id_comp]
  rw [← Category.assoc, show lift (𝟙 S) (SSet.const q) ≫ (β_ S _).hom = lift (SSet.const q) (𝟙 S)
    from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  rfl

/-- **The component of the middle cut.** The cut in the middle of the cut circle of the selected
boundary is in the component of the middle corner of the circle. -/
theorem π₀_mk_middleCut (s : Slices.directionSimplices _⦋0⦌) :
    SSet.π₀.mk (cutsAt (SimplexCategory.σ (0 : Fin 1))
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (cutsAt (SimplexCategory.δ (2 : Fin 3)) (TwoDim.topCurve (𝟙 CircleValue.curves) s)))) =
      SSet.π₀.mk (CircleValue.pointAt
        ((CircleValue.curves.map (CircleValue.corner 1)).app (op ⦋0⦌)
          (((forgetColour Slices.Directions).app _).app (op ⦋0⦌)
            (Slices.circleVertex Slices.capColour)))) := by
  let C := CircleValue.curves
  let α : forgetLast.obj (Local.Index.mk 1 (cellIndex 2 0)) ⟶
      joinIndex.obj (Local.Index.mk 1 (cellIndex 0 0)) :=
    CircleValue.rowBack 1 2 ≫ lineMap 1 (SimplexCategory.δ (2 : Fin 3)) ≫
      lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ lineMap 1 (SimplexCategory.σ (0 : Fin 1))
  have hα : TwoDim.circleTop ≫ α = CircleValue.corner 1 ≫
      (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
        DimensionOne.Index.mk 1 0 ⟶ joinIndex.obj (Local.Index.mk 1 (cellIndex 0 0))) := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl))
  have key : ∀ {j₀ j₁ j₂ j₃ j₄ : DimensionOne.Index} (a : j₀ ⟶ j₁) (b : j₁ ⟶ j₂) (c : j₂ ⟶ j₃)
      (e : j₃ ⟶ j₄) (x : (C.obj j₀) _⦋0⦌), (C.map e).app (op ⦋0⦌) ((C.map c).app (op ⦋0⦌)
        ((C.map b).app (op ⦋0⦌) ((C.map a).app (op ⦋0⦌) x))) =
      (C.map (a ≫ b ≫ c ≫ e)).app (op ⦋0⦌) x := fun a b c e x ↦ by
    rw [C.map_comp, C.map_comp, C.map_comp]
    rfl
  have key₂ : ∀ {j₀ j₁ j₂ : DimensionOne.Index} (a : j₀ ⟶ j₁) (b : j₁ ⟶ j₂) (x : (C.obj j₀) _⦋0⦌),
      (C.map b).app (op ⦋0⦌) ((C.map a).app (op ⦋0⦌) x) =
        (C.map (a ≫ b)).app (op ⦋0⦌) x := fun a b x ↦ by
    rw [C.map_comp]
    rfl
  refine Eq.trans (Eq.trans (congrArg SSet.π₀.mk ?_)
    (π₀_mk_app_eq (C.map α) (TwoDim.π₀_mk_topArcs s))) (congrArg SSet.π₀.mk ?_)
  · exact key _ _ _ _ _
  · exact ((key₂ _ _ _).trans (congrArg (fun t ↦ (C.map t).app (op ⦋0⦌) _) hα)).trans
      (key₂ _ _ _).symm

end FusionFieldTheory.Extension
