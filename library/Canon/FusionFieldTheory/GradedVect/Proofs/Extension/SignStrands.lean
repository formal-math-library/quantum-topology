/-
The strands right of the cut of an exchange as rows.
-/
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.Lemmas.HigherCat.KanEdge
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ElbowRows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleReadings
import Canon.FusionFieldTheory.Proofs.Extension.RowArrow

/-!
# The strands of an exchange

On a level of the square right of the cut with only the last sheet, the heights move to a strand
which stands still, so the curve of the row is joined to a curve cut twice at one time. Hence a
row over it is invertible, and so is every value on it.

## Main results

* `FusionFieldTheory.Extension.exists_π₀_mk_strandCurve`: **the curve of a strand.**
* `FusionFieldTheory.Extension.isInvertible_strandRow`: **rows over strands are invertible.**
* `FusionFieldTheory.Extension.isIso_strandValue`: **values on them are invertible.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Sites.Exchange
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j i : Fin 2) {m : ℕ} [NeZero m]
  {f : Fin 3 → Option (Fin m)} (hf : f 0 = none ∧ f 1 = none)

/-- The row of a square right of the cut on a level, read as a curve. -/
abbrev strandCurve (f : Fin 3 → Option (Fin m)) :
    ((fieldBord (frameType 1 1)).obj (lineIndex m ⦋1⦌)) _⦋0⦌ :=
  (rowCurves m 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
    ((saddleSub.toDiagram.map (secondIndex m 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌)
      (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)))

include hf in
/-- **The curve of a strand** is, up to components, a curve cut twice at one time. -/
theorem exists_π₀_mk_strandCurve :
    ∃ κ₀, SSet.π₀.mk (strandCurve hv j i f) = SSet.π₀.mk (stillCut 1 κ₀) := by
  let S := saddleSub.toDiagram
  have hi : ∀ p : Fin 2,
      SSet.π₀.mk ((S.map (secondIndex m 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ p))).app (op ⦋0⦌)
        (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)) =
      SSet.π₀.mk (rightSquare hv j (atEnd 0) rightLines le_rightLines
        (OrderHom.const (Fin 1) (0 : Fin 2)) f) := fun p ↦ by
    refine (π₀_mk_app_eq _ (SSet.π₀.sound (SSet.Edge.mk (rightSquare hv j progress rightLines
      le_rightLines OrderHom.id f) (map_simplex_rightSquare _ fun x ↦ progress_map 1 x)
      ((map_simplex_rightSquare _ fun x ↦ progress_map 0 x).trans
        (map_second_rightSquare_end (e₀ := OrderHom.const (Fin 1) (0 : Fin 2))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).symm)))).trans (congrArg SSet.π₀.mk ?_)
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← S.map_comp,
      show secondIndex m 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
          secondIndex m 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ p) = secondIndex m 1 (𝟙 ⦋0⦌) from
        Prod.ext rfl (Quiver.Hom.unop_inj (funext fun d ↦ by
          fin_cases d <;> first | rfl | exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))]
    exact map_second_rightSquare_end (𝟙 ⦋0⦌)
  have hside : (S.map (secondIndex m 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel j)))).app
      (op ⦋0⦌) (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f) =
      lastMember hv j (atStart 0) rightLines rightLines
        (fun q ↦ ⟨le_rightLines q, le_rightLines q⟩) f hf :=
    map_second_rightSquare rfl
  let z₀ := lastMember hv j (atStart 0) (OrderHom.const (Fin 1) 1) (OrderHom.const (Fin 1) 1)
    (le_const le_rfl) f hf
  have hmove : SSet.π₀.mk (lastMember hv j (atStart 0) rightLines rightLines
      (fun q ↦ ⟨le_rightLines q, le_rightLines q⟩) f hf) = SSet.π₀.mk
      ((S.map (cellMap m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).app (op ⦋0⦌) z₀) := by
    rw [show cellMap m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌) =
      firstIndex m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) 0 from Prod.ext rfl
        (Quiver.Hom.unop_inj (funext fun d ↦ by fin_cases d <;> rfl))]
    refine SSet.π₀.sound (SSet.Edge.mk (lastMember hv j progress rightLines (OrderHom.const _ 1)
      (fun q ↦ ⟨le_rightLines q, le_rfl⟩) f hf) (map_simplex_lastMember 1 rfl) ?_)
    exact (map_simplex_lastMember (l₂ := OrderHom.const _ 1) (hl₂ := le_const le_rfl) 0 rfl).trans
      (map_first_lastMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)).symm
  refine ⟨(rowCurves m 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) z₀),
    (π₀_mk_app_eq (rowCurves m 1) (π₀_mk_app_eq (saddleOriented.app _) (((hi i).trans
      (hi (sideLevel j)).symm).trans ((congrArg SSet.π₀.mk hside).trans hmove)))).trans
        (congrArg SSet.π₀.mk ?_)⟩
  rw [← app_map_index saddleOriented _ z₀]
  exact app_comp_eq (rowCurves_map m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    ((saddleOriented.app _).app (op ⦋0⦌) z₀)

variable {M : Local.Diagram 2} {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ M}
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {a b e : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0} {R : a ⟶ b}
  (hR : mapPoint (pinnedι _) R.edge =
    (curveCells φ m 1 0).app (op ⦋0⦌) (strandCurve hv j i f))

include hf hR in
/-- **Rows over strands are invertible.** -/
theorem isInvertible_strandRow : IsInvertible R := by
  obtain ⟨κ₀, hκ⟩ := exists_π₀_mk_strandCurve hv j i hf
  refine isInvertible_of_π₀_mk_eq_σ R ((curveCells φ m 0 0).app (op ⦋0⦌) κ₀) ?_
  rw [hR]
  refine (π₀_mk_app_eq (curveCells φ m 1 0) hκ).trans (congrArg SSet.π₀.mk ?_)
  rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 from
    Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _]
  exact (congrArg (fun t ↦ t.app (op ⦋0⦌) κ₀)
    (curveCells_map φ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).symm

include hf hR in
/-- **Values on rows over strands are invertible.** -/
theorem isIso_strandValue (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    {Fa : e ⟶ a} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb}
    (hV : IsRowValue W u (strandCurve hv j i f) V) : IsIso V := by
  obtain ⟨κ₀, hκ⟩ := exists_π₀_mk_strandCurve hv j i hf
  have := DimensionOne.kanComplex_fieldBord_obj (frameType 1 1) (lineIndex m ⦋1⦌)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hκ
  have := hV.isIso_homMk_of_path hW hu hue γ hR
  exact (BicatCoslice.isStrong_of_isIso
    (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V)).isTight.isIso

end FusionFieldTheory.Extension
