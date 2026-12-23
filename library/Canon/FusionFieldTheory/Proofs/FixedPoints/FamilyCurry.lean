/-
Maps of diagrams out of a product with parameters, as families of maps.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.MappingTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.FusionFieldTheory.Proofs.FixedPoints.EvaluationShift

/-!
# Families of maps of diagrams

Maps of diagrams out of a product with a simplicial set `K` are families over `K` of maps of
diagrams, naturally in the target, and restriction to a vertex of `K` is evaluation there.

## Main definitions and results

* `FusionFieldTheory.familyCurry`: the families.
* `FusionFieldTheory.isIso_familyCurry`: they are all families.
* `FusionFieldTheory.familyCurry_postcomp`: naturality.
* `FusionFieldTheory.familyCurry_evalVertex`: restriction to a vertex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Canon (mapSpace)
open Canon.mapSpace (tensorEquiv homEquiv homEquiv_tensorEquiv)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] (X : J ⥤ SSet.{u}) {Z Z' : J ⥤ SSet.{u}} (K : SSet.{u})

/-- The tensor correspondence is natural in the target. -/
theorem tensorEquiv_postcomp (g : Z ⟶ Z') {C : SSet.{u}}
    (ψ : C ⟶ mapSpace (X ⋙ tensorRight K) Z) :
    tensorEquiv X Z' K C (ψ ≫ Canon.mapSpace.postcomp _ g) =
      tensorEquiv X Z K C ψ ≫ Canon.mapSpace.postcomp X g := by
  refine homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  rw [homEquiv_tensorEquiv]
  change _ = (homEquiv (tensorEquiv X Z K C ψ)).app j ≫ g.app j
  rw [homEquiv_tensorEquiv, Category.assoc]
  rfl

variable (Z) in
/-- Maps out of the product with `K`, as families over `K`. -/
def familyCurry : mapSpace (X ⋙ tensorRight K) Z ⟶ (ihom K).obj (mapSpace X Z) :=
  curry (tensorEquiv X Z K _ (𝟙 _))

variable (Z) in
/-- Every family comes from one map out of the product. -/
theorem isIso_familyCurry : IsIso (familyCurry X Z K) := by
  refine ⟨(tensorEquiv X Z K _).symm ((ihom.ev K).app (mapSpace X Z)),
    (tensorEquiv X Z K _).injective ?_, uncurry_injective ?_⟩
  · rw [CobordismLow.MappingTensor.tensorEquiv_naturality, Equiv.apply_symm_apply,
      ← uncurry_eq, familyCurry, uncurry_curry]
  · rw [uncurry_natural_left, familyCurry, uncurry_curry,
      ← CobordismLow.MappingTensor.tensorEquiv_naturality, Category.comp_id,
      Equiv.apply_symm_apply, uncurry_id_eq_ev]

/-- The families are natural in the target. -/
theorem familyCurry_postcomp (g : Z ⟶ Z') :
    familyCurry X Z K ≫ (ihom K).map (Canon.mapSpace.postcomp X g) =
      Canon.mapSpace.postcomp _ g ≫ familyCurry X Z' K := by
  refine uncurry_injective ?_
  rw [uncurry_natural_right, familyCurry, uncurry_curry, familyCurry, uncurry_natural_left,
    uncurry_curry, ← CobordismLow.MappingTensor.tensorEquiv_naturality, Category.comp_id,
    ← tensorEquiv_postcomp, Category.id_comp]

/-- Restriction to a vertex is evaluation of the family there. -/
theorem familyCurry_evalVertex {n : ℕ} (X Z : CobordismLow.Local.Diagram n) (K : SSet.{0})
    (v : K _⦋0⦌) :
    familyCurry X Z K ≫ Canon.evalVertex v (mapSpace X Z) =
      Canon.mapSpace.precomp (CobordismLow.Local.insertParam X v) Z := by
  rw [Canon.comp_evalVertex, familyCurry, uncurry_curry]
  refine Eq.trans ?_ (Category.id_comp _)
  exact (tensorEquiv_comp_precomp_insertParam v _ (fun _ => rfl) (𝟙 _)).symm

end FusionFieldTheory
