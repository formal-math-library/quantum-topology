import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCorner
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitPins
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounit

/-!
# Counits among the values of coherent transformations

In the cobar construction the value on a box carries a counit over the value on a triangle
exactly when the value of the coherent transformation on the box, preceded by its paths on the
two edges, is a counit class on its value on the triangle.

## Main results

* `CobordismProgram.Oriented.isCounitSquare_modelPoint_iff_class`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (IsCounitSquare)
open CobordismProgram.Noncompact (IsCounitClass)
open Canon.InjectiveReplacement (unit)

noncomputable section

namespace CobordismProgram.Oriented

variable {F Z : Local.Diagram 2} (φ : (coherentNat F Z) _⦋0⦌) {jb jt je : Local.Index 2}
  (Hb : jb ⟶ boxIndex) (Ht : jt ⟶ topIndex) (He : je ⟶ edgeIndex) {lb : jb ⟶ je} {lt : jt ⟶ je}

/-- **Counits on values in the cobar construction are counit classes of the values.** -/
theorem isCounitSquare_modelPoint_iff_class (hZ : ∀ d, SSet.KanComplex (Z.obj d))
    (hW : IsSymmetricMonoidalComplete
      (Functor.curry.obj (Canon.InjectiveReplacement.obj Z)))
    (hlb : Hb ≫ lowerArrow = lb ≫ He) (hlt : Ht ≫ longArrow = lt ≫ He)
    {b : (F.obj jb) _⦋0⦌} {t : (F.obj jt) _⦋0⦌}
    (h : (F.map lb).app (op ⦋0⦌) b = (F.map lt).app (op ⦋0⦌) t)
    {u v : HoArrow (diagramCells Z _⦋1⦌)}
    (hu : HoArrow.IsComposite u (edgeJoin φ He lb b) (edgeJoin φ He lt t))
    (hv : HoArrow.IsComposite u (boxArrow φ Hb b) v) :
    IsCounitSquare (isSegalSpace_cells_row hW (1 : ℕ)) (isSegalSpace_cells_column hW (1 : ℕ))
        (((Canon.InjectiveReplacement.obj Z).map Hb).app (op ⦋0⦌) (modelPoint φ jb b))
        (((Canon.InjectiveReplacement.obj Z).map Ht).app (op ⦋0⦌) (modelPoint φ jt t)) ↔
      IsCounitClass (isSegalSpace_cells_row hW (1 : ℕ)) (isSegalSpace_cells_column hW (1 : ℕ))
        (((unit Z).app topIndex).app (op ⦋0⦌)
          ((Z.map Ht).app (op ⦋0⦌) ((coherentNat.evalAt jt t).app (op ⦋0⦌) φ)))
        (v.map ((unitCells Z).app (op ⦋1⦌))) := by
  have hM := isSegalSpace_cells_row hW (1 : ℕ)
  obtain ⟨w, h₁, h₂⟩ := exists_isComposite_lowerSide φ Hb Ht He hZ (hM _) hlb hlt h hu hv
  have hend : ∀ i {x}, intervalVertex i ≫ valuePath φ Ht t = SSet.const x →
      pathEnd (valuePath φ Ht t) i = x := fun i x e ↦
    (congrArg SSet.yonedaEquiv e).trans (SSet.yonedaEquiv_const _)
  rw [← map_δ_pathArrow] at h₂
  refine (Noncompact.isCounitClass_ofEdge_iff
    (isCompleteSegalSpace_cells_row hW (1 : ℕ))).symm.trans ?_
  exact (Noncompact.isCounitClass_congr (isIso_map_pathArrow (hM _) _)
    ((constMap_app_zero_apply _ _).trans (hend 0 (vertex_valuePath φ Ht t).1))
    ((constMap_app_zero_apply _ _).trans (hend 1 (vertex_valuePath φ Ht t).2)) h₂
    (isIso_map_pathArrow (hM _) _) h₁).symm

end CobordismProgram.Oriented
