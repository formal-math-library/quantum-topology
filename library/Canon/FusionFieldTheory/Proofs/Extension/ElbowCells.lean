/-
The value beside the fold of a row of pairs as the fold of a cell over two labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ElbowBracketing
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel

/-!
# The value on the fold of a row of pairs

A value on the fold of a row over two labels, out of the fold of the boundary at its start, is the
fold of the value on the row, read at boundaries on the folds.

## Main results

* `FusionFieldTheory.Extension.exists_foldReading`: the value as the fold of a cell.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- A value moved along equalities of its boundaries. -/
private theorem moved_value {B : Type*} [Bicategory B] {e T o : B} {F₀ F₁ FT : e ⟶ T}
    {g : T ⟶ o} {G₀ G₁ D : e ⟶ o} (hF : F₀ = F₁) (hG : G₀ = G₁) {V₀ : F₀ ≫ g ⟶ G₀}
    {V₁ : F₁ ≫ g ⟶ G₁} (hV : HEq V₀ V₁) (ρ₁ : F₁ ≅ FT) (τ : G₁ ≅ D) :
    (eqToIso hF ≪≫ ρ₁).inv ▷ g ≫ V₀ ≫ (eqToIso hG ≪≫ τ).hom = ρ₁.inv ▷ g ≫ V₁ ≫ τ.hom := by
  subst hF hG
  obtain rfl := eq_of_heq hV
  simp

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M 2)) 0}
  {e x Q T a b o : LabelBicat hM oneLabel} (ue : TensorObj hM e e e) (v : TensorObj hM x Q T)
  (w : TensorObj hM a b o) {n : v.pair ⟶ w.pair} {κ : (F.obj (lineIndex 2 ⦋1⦌)) _⦋0⦌}
  {H : ue.pair ⟶ v.pair} {F₁ FT : e ⟶ T} {G₁ fo : e ⟶ o}
  {Vg : F₁ ≫ (labelHom hM gammaFold v.fold_eq w.fold_eq).obj n ⟶ G₁}

/-- **The value on the fold of a row of pairs is the fold of a cell over two labels.** -/
theorem exists_foldReading (hW : IsStrictBoundary φ W 2 h₂)
    (hu : imageAt (pinnedι _) u = headValue h₂ 0) (hue : markOf (pinnedMark _) u = ue.pair.mark)
    (hn : mapPoint (pinnedι _) n.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ)
    (hH : IsBoundary W u (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ) (startOf n.edge) H.edge)
    (hVg : IsRowValue W (labelPin gammaFold u) (labelCut gammaFold κ) Vg) (ρ₁ : F₁ ≅ FT)
    (τ : G₁ ≅ fo) :
    ∃ (N : ue.pair ⟶ w.pair) (Bn : H ≫ n ⟶ N)
      (hF : (labelHom hM gammaFold ue.fold_eq v.fold_eq).obj H = F₁)
      (ρN : (labelHom hM gammaFold ue.fold_eq w.fold_eq).obj N ≅ fo),
      IsRowValue W u κ Bn ∧
        foldReading ue v w (eqToIso hF ≪≫ ρ₁) ρN Bn = ρ₁.inv ▷ _ ≫ Vg ≫ τ.hom := by
  have ht : levelMap (const ⦋0⦌ ⦋1⦌ 1) n.edge = endOf n.edge :=
    congrArg (levelMap · n.edge) (by decide)
  obtain ⟨N, hN⟩ := exists_isBoundary (a := w.pair) hW hu hue (ht ▸ imageAt_vertex_of_row hn 1)
    n.end_eq
  obtain ⟨Bn, hB⟩ := exists_isRowValue hW hu hn hH hN
  have hB₁ := hB.map_label gammaFold ue.fold_eq v.fold_eq w.fold_eq
  have hF : (labelHom hM gammaFold ue.fold_eq v.fold_eq).obj H = F₁ :=
    hB₁.isBoundary.1.eq hVg.isBoundary.1
  have hG : (labelHom hM gammaFold ue.fold_eq w.fold_eq).obj N = G₁ :=
    hB₁.isBoundary.2.eq hVg.isBoundary.2
  refine ⟨N, Bn, hF, eqToIso hG ≪≫ τ, hB, moved_value hF hG ?_ ρ₁ τ⟩
  subst hF hG
  exact heq_of_eq (hB₁.unique hVg)

end FusionFieldTheory.Extension
