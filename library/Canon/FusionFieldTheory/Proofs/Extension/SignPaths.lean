/-
The squares of the two signs over paths of end columns.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeValue
import Canon.FusionFieldTheory.Proofs.Extension.SignColumns
import Canon.FusionFieldTheory.Proofs.Extension.SignMarks

/-!
# The squares of the two signs over paths of columns

The end columns of the second sign of a saddle passing a cusp can be carried from those of the
first along the sign, with the same marks. So there are squares of both signs over three objects,
meeting in their columns at the cuts, whose end columns are joined by paths of pinned columns over
the whole member along the sign.
The mark of the first column has any given image over no labels.

## Main results

* `FusionFieldTheory.Extension.exists_signSquares_paths`: **squares of the signs over paths**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2}

/-- **The squares of the signs over paths of columns.** -/
theorem exists_signSquares_paths (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {v : Fin 2 → Fin 2 → ℝ}
    (hv : LinearIndependent ℝ v) (hF : Canon.IsInjectivelyFibrant Z)
    (p : levelPoint (labelCells Z 0) 0) :
    ∃ (M : LabelBicat hZ threeLabel) (γL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋1⦌)
      (γR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋1⦌)
      (cL₀ cL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (cR₀ cR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (S₀ : SignSquares y hv 0 cL₀ cR₀) (S₁ : SignSquares y hv 1 cL₁ cR₁)
      (_ : columnAt 1 S₀.left = labelImage (leftPair 0) S₀.middle ∧
        columnAt 1 S₀.right = labelImage (rightInto 0) cR₀)
      (_ : columnAt 1 S₁.left = labelImage (leftPair 1) S₁.middle ∧
        columnAt 1 S₁.right = labelImage (rightInto 1) cR₁),
      (((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 1 γL = cL₀ ∧
        ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 0 γL = cL₁ ∧
        ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 1 γR = cR₀ ∧
        ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 0 γR = cR₁) ∧
      (imageAt (pinnedι _) γL = saddleValue y (leftMember hv edgeSign abs_edgeSign_le
          (atStart 1) OrderHom.id some) ∧
        imageAt (pinnedι _) γR = saddleValue y (rightMember hv edgeSign abs_edgeSign_le
          (atStart 1) OrderHom.id allSheets)) ∧
      (imageAt (pinnedι _) cL₀ = leftValue y hv 0 ∧ imageAt (pinnedι _) cL₁ = leftValue y hv 1 ∧
        imageAt (pinnedι _) cR₀ = rightValue y hv 0 ∧
        imageAt (pinnedι _) cR₁ = rightValue y hv 1) ∧
      columnMark cL₀ = M.mark ∧ columnMark cL₁ = M.mark ∧
        columnMark cR₀ = ((labelMap hZ lastLabel).obj M).mark ∧
        columnMark cR₁ = ((labelMap hZ lastLabel).obj M).mark ∧
      HigherCat.Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (gammaToZero 3))) M.mark =
        p := by
  obtain ⟨cL₀, hL₀, hp⟩ := exists_leftColumn_zeroImage hZ hF y hv 0 p
  obtain ⟨cM₀, hM₀, hmark₀, T₀, hT₀, hT₀', hT₀'', hidle₀⟩ := exists_middleColumn hZ y hv 0 hF hL₀
  obtain ⟨cR₀, hR₀, hmR⟩ := exists_rightColumn hZ y hv hF hM₀
  have hpL : ((labelCells Z 3 _⦋0⦌) _⦋1⦌).δ 1 (saddleValue y (leftMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id some)) = imageAt (pinnedι _) cL₀ :=
    Eq.trans ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_leftMember _ (fun x ↦ edgeSign_map 1 x) fun _ ↦ rfl))) hL₀.symm
  obtain ⟨γL, hγL, hγL₁, -, hmarksL⟩ :=
    exists_path_lift (isSegalSpace_cells_row hZ (3 : ℕ)) 1 _ cL₀ hpL
  have hpR : ((labelCells Z 1 _⦋0⦌) _⦋1⦌).δ 1 (saddleValue y (rightMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id allSheets)) = imageAt (pinnedι _) cR₀ :=
    Eq.trans ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_rightMember _ (fun x ↦ edgeSign_map 1 x) fun _ ↦ rfl))) hR₀.symm
  obtain ⟨γR, hγR, hγR₁, -, hmarksR⟩ :=
    exists_path_lift (isSegalSpace_cells_row hZ (1 : ℕ)) 1 _ cR₀ hpR
  have hL₁ : imageAt (pinnedι _) (((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 0 γL) =
      leftValue y hv 1 :=
    (SSet.δ_naturality_apply _ 0 γL).trans ((congrArg _ hγL).trans ((map_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_simplex_leftMember _ (fun x ↦ edgeSign_map 0 x) fun _ ↦ rfl))))
  have hR₁ : imageAt (pinnedι _) (((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 0 γR) =
      rightValue y hv 1 :=
    (SSet.δ_naturality_apply _ 0 γR).trans ((congrArg _ hγR).trans ((map_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_simplex_rightMember _ (fun x ↦ edgeSign_map 0 x)
        fun _ ↦ rfl))))
  obtain ⟨cM₁, hM₁, hmark₁, T₁, hT₁, hT₁', hT₁'', hidle₁⟩ := exists_middleColumn hZ y hv 1 hF hL₁
  obtain ⟨S₀, hc₀⟩ := exists_signSquares_column hL₀ hM₀ hmark₀ hR₀ hT₀ hT₀' hT₀'' hidle₀
  obtain ⟨S₁, hc₁⟩ := exists_signSquares_column hL₁ hM₁ hmark₁ hR₁ hT₁ hT₁' hT₁'' hidle₁
  have hmR' : columnMark cR₀ = HigherCat.Bridge.mapPoint
      (cellsMap 1 ((Functor.curry.obj Z).map lastLabel)) (columnMark cL₀) :=
    hmR.trans (congrArg _ hmark₀)
  exact ⟨⟨columnMark cL₀⟩, γL, γR, _, _, _, _, S₀, S₁, hc₀, hc₁, ⟨hγL₁, rfl, hγR₁, rfl⟩, ⟨hγL, hγR⟩,
    ⟨hL₀, hL₁, hR₀, hR₁⟩, rfl, hmarksL 0, hmR', (hmarksR 0).trans hmR', hp⟩

end FusionFieldTheory.Extension
