/-
Constant pins of the first column of a family of shifted cells, over all labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains
import Canon.FusionFieldTheory.Proofs.Extension.RowImage

/-!
# Pins at the head

A natural first column of shifted cells has over every pointed set a value at the head. The
constant pins of these values have the values as marks and go to one another under maps of labels,
so their marks are units of the label bicategories that every map of labels keeps.

## Main results

* `FusionFieldTheory.Extension.exists_headPins`: **the pins at the head over all labels.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels colLevels)
open FusionFieldTheory.CircleValue (headCell)

noncomputable section

namespace FusionFieldTheory.Extension

variable {M : Local.Diagram 2} (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M))
  (z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)

/-- The values at the head of a natural first column are natural in the labels. -/
theorem map_headValue {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') :
    mapPoint (cellsMap 1 ((Functor.curry.obj M).map g))
        (headValue (z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0) =
      headValue (z₀.app (Local.Index.mk m' (cellIndex 0 0)) ≫ M.map (headCell m' 0 0)) 0 := by
  let γ : Local.Index.mk m (cellIndex 0 0) ⟶ Local.Index.mk m' (cellIndex 0 0) := (g, 𝟙 _)
  have e : (z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (headCell m 0 0)) ≫ M.map γ =
      z₀.app (Local.Index.mk m' (cellIndex 0 0)) ≫ M.map (headCell m' 0 0) := by
    have hn : z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map ((onLevels colLevels).map γ) =
        z₀.app (Local.Index.mk m' (cellIndex 0 0)) :=
      (z₀.naturality γ).symm.trans (Category.id_comp _)
    have hc : headCell m 0 0 ≫ γ = (onLevels colLevels).map γ ≫ headCell m' 0 0 :=
      Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
        (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))
    rw [Category.assoc, ← M.map_comp, hc, M.map_comp, ← Category.assoc]
    exact congrArg (· ≫ _) hn
  exact congrArg (fun t ↦ (toUnit Δ[0] ≫ t).app (op ⦋0⦌)
    (SSet.stdSimplex.objMk (OrderHom.const _ 0))) e

/-- **The pins at the head.** A natural first column has over all labels units that the maps of
labels keep and pins of the values at the head with their marks, natural in the labels. -/
theorem exists_headPins :
    ∃ (U : ∀ m : SegalGamma, LabelBicat hM m)
      (u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0),
      (∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m') ∧
      (∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue
        (z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0) ∧
      (∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark) ∧
      ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m' :=
  ⟨fun m ↦ ⟨headValue (z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0⟩,
    fun m ↦ pinPoint
      (headValue (z₀.app (Local.Index.mk m (cellIndex 0 0)) ≫ M.map (headCell m 0 0)) 0),
    fun g ↦ congrArg MarkedBicat.mk (map_headValue z₀ g),
    fun _ ↦ mapPoint_pinnedι_pinPoint _, fun _ ↦ markOf_pinPoint _,
    fun g ↦ (mapPoint_pinnedMap_pinPoint _ _).trans (congrArg pinPoint (map_headValue z₀ g))⟩

end FusionFieldTheory.Extension
