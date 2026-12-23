/-
A loop of halves moves the half only on its side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.MovingVertex

/-!
# Loops of halves

A loop of surfaces of length one with still first vertex moves the circle of its second vertex
along a loop.  Where the loop of the marks of this circle is null homotopic it gives a cell of the
circle, and the cell moves the surface only by a cell of its side.

## Main results

* `FusionFieldTheory.CosliceTwo.at_loopPath`, `loopPath_first`: the path of families of a loop.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_moved_half_of_loop`: **cells of loops move
  the half only on its side.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CosliceTwo.SquareValues (firstVertex secondVertex)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {δ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌} (ℓ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋1⦌)

/-- The path of families of an edge of surfaces. -/
abbrev loopPath : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌ :=
  surfacePath (SSet.yonedaEquiv.symm ℓ)

/-- The path of families of a loop is a loop. -/
theorem at_loopPath (hℓ₁ : ((surfaces Z m z).obj (op ⦋1⦌)).δ 1 ℓ = δ)
    (hℓ₀ : ((surfaces Z m z).obj (op ⦋1⦌)).δ 0 ℓ = δ) (j : Fin 2) :
    (loopPath ℓ).at_ j = surfaceData δ := by
  refine (at_surfacePath _ j).trans (congrArg surfaceData
    (((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)).trans
      ?_))
  change ((surfaces Z m z).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ℓ = δ
  fin_cases j
  · exact (congrArg (fun u : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((surfaces Z m z).obj (op ⦋1⦌)).map u.op ℓ)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)).trans hℓ₁
  · exact (congrArg (fun u : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((surfaces Z m z).obj (op ⦋1⦌)).map u.op ℓ)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)).trans hℓ₀

/-- Where the first vertex is still, so is the path of families there. -/
theorem loopPath_first (hℓ : ∃ x, ((surfaces Z m z).map firstVertex.op).app (op ⦋1⦌) ℓ =
      ((surfaces Z m z).obj (op ⦋0⦌)).σ 0 x) :
    (loopPath ℓ).path firstVertex firstVertex (isBelow_self _) =
      SSet.const (((loopPath ℓ).at_ 0).point firstVertex firstVertex (isBelow_self _)) := by
  obtain ⟨x, hx⟩ := hℓ
  have hp : (loopPath ℓ).path firstVertex firstVertex (isBelow_self _) =
      SSet.const ((surfaceRestrict Z m z (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)).app (op ⦋0⦌) x) := by
    refine ((loopPath ℓ).path_congr (Category.id_comp _).symm (Category.id_comp _).symm _
      ((isBelow_self (𝟙 ⦋0⦌)).postcomp firstVertex)).trans ?_
    refine (congrArg (_ ≫ ·) (map_surfaceRestrict Z m z firstVertex (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (isBelow_self _)).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (?_ : _ = SSet.const x)).trans (SSet.const_comp _ _)))
    rw [SSet.yonedaEquiv_symm_comp, hx, FusionFieldTheory.yonedaEquiv_symm_σ]
  exact hp.trans (congrArg SSet.const (eq_of_const_eq ((SSet.comp_const _ _).symm.trans
    ((congrArg (intervalVertex 0 ≫ ·) hp.symm).trans
      ((loopPath ℓ).intervalVertex_comp_path 0 _ _ _)))))

namespace SquareValues

variable {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y}
  {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}

/-- **Cells of loops move the half only on its side.**  The cell of the circle along a loop of
halves at `δ` with still first vertex moves the cell of `δ` only by a cell of its side. -/
theorem exists_moved_half_of_loop (S : V.VertexPins (loopPath ℓ) (surfaceData δ))
    (hℓ₁ : ((surfaces Z m z).obj (op ⦋1⦌)).δ 1 ℓ = δ)
    (hℓ₀ : ((surfaces Z m z).obj (op ⦋1⦌)).δ 0 ℓ = δ)
    (hℓ : ∃ x, ((surfaces Z m z).map firstVertex.op).app (op ⦋1⦌) ℓ =
      ((surfaces Z m z).obj (op ⦋0⦌)).σ 0 x)
    (ha : V.circleObj (surfaceData δ) 0 = a) (hb : V.circleObj (surfaceData δ) 1 = b)
    (ho : V.lastObj (surfaceData δ) = o)
    (hi : fi.edge = (V.circleArr (hW := hW) (surfaceData δ) 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) (surfaceData δ) 1 1 le_rfl).edge) :
    ∃ σ : V.sideHomAt (surfaceData δ) 0 1 (by decide) ha hb ⟶
        V.sideHomAt (surfaceData δ) 0 1 (by decide) ha hb,
      V.surfaceHomAt (surfaceData δ) 0 1 (by decide) ha hb ho hi hj ≫
          V.sideHomAt (surfaceData δ) 0 1 (by decide) ha hb ◁
            S.circleCell (at_loopPath ℓ hℓ₁ hℓ₀) (loopPath_first ℓ hℓ) hj =
        V.surfaceHomAt (surfaceData δ) 0 1 (by decide) ha hb ho hi hj ≫ σ ▷ fj :=
  S.exists_moved (at_loopPath ℓ hℓ₁ hℓ₀) (loopPath_first ℓ hℓ) ha hb ho hi hj

end SquareValues

end FusionFieldTheory.CosliceTwo
