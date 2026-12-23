/-
The value at the head of a constant family.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains
import Canon.FusionFieldTheory.Proofs.Extension.RowPins
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace

/-!
# The head of a constant family

A head which is constant in a power has the constant family on a vertex as its value, and so a
boundary marked by it is in the component of a constant family.

## Main results

* `FusionFieldTheory.Extension.exists_headValue_constPower`: **heads of constant families.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open FusionFieldTheory.Codiagonal (onLevels colLevels)
open FusionFieldTheory.CircleValue (headCell)

noncomputable section

namespace FusionFieldTheory.Extension

variable {M : Local.Diagram 2} (K : SSet.{0})

/-- **Heads of constant families.** The value of a head which is constant in a power is the
constant family on a vertex. -/
theorem exists_headValue_constPower
    (z : (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit SSet.{0}) ⟶
      onLevels colLevels ⋙ M) (m : ℕ) :
    ∃ q, SSet.π₀.mk (headValue
        ((z ≫ constPower (onLevels colLevels ⋙ M) K).app (Local.Index.mk m (cellIndex 0 0)) ≫
          (M ⋙ ihom K).map (headCell m 0 0)) 0) =
      SSet.π₀.mk (((constPower M K).app (Local.Index.mk m (cellIndex 0 0))).app (op ⦋0⦌) q) :=
  ⟨_, congrArg SSet.π₀.mk (congrArg (fun t =>
    (CartesianMonoidalCategory.toUnit Δ[0] ≫ t).app (op ⦋0⦌)
      (SSet.stdSimplex.objMk (OrderHom.const _ 0)))
    ((Category.assoc _ _ _).trans ((congrArg (z.app _ ≫ ·)
      ((constPower M K).naturality (headCell m 0 0)).symm).trans (Category.assoc _ _ _).symm)))⟩

end FusionFieldTheory.Extension
