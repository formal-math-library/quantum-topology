/-
The values on the rows of the ends of a path of pinned squares of members.
-/
import Canon.FusionFieldTheory.Proofs.Extension.OuterValues
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints
import Canon.FusionFieldTheory.Proofs.Extension.SquareValues

/-!
# Values along a path of pinned squares

Along a path of pinned squares of members the transports of the boundaries are natural. So cells
of the rows carry the square at the first end to that at the last, and cells of the upper
boundaries make the values on the rows, read at these through the transports, agree.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_pathValues`: **values along the path.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0} {hF : Canon.IsInjectivelyFibrant Z}
  {e T o : LabelBicat hZ oneLabel}

/-- **Values along a path of pinned squares.** -/
theorem exists_pathValues (hW : IsStrictBoundary φ W 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (z : (D.Pins 1 1) _⦋1⦌)
    {c c' : (D.Pins 1 1) _⦋0⦌} (hc : (D.Pins 1 1).δ 1 z = c) (hc' : (D.Pins 1 1).δ 0 z = c')
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c = k)
    (hk' : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c' = k') {l l' m m' : T ⟶ o}
    (hl : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = l.edge)
    (hl' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = l'.edge)
    (hm : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = m.edge)
    (hm' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = m'.edge)
    {P P₁ FT FT₁ : e ⟶ T} {Q Q₁ fo fo₁ : e ⟶ o}
    {V : P ≫ l ⟶ Q} {V' : FT ≫ l' ⟶ fo} {U : P₁ ≫ m ⟶ Q₁} {U' : FT₁ ≫ m' ⟶ fo₁}
    (hV : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) V)
    (hV' : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) V')
    (hU : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c') U)
    (hU' : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c') U')
    {ω : P ≅ FT} {ω₁ : P₁ ≅ FT₁} {η : Q ≅ fo} {η₁ : Q₁ ≅ fo₁}
    (hω : D.IsTransport hW hu hZ hF ((D.squareColumn 0).app (op ⦋0⦌) c) ω)
    (hω₁ : D.IsTransport hW hu hZ hF ((D.squareColumn 0).app (op ⦋0⦌) c') ω₁)
    (hη : D.IsTransport hW hu hZ hF ((D.squareColumn 1).app (op ⦋0⦌) c) η)
    (hη₁ : D.IsTransport hW hu hZ hF ((D.squareColumn 1).app (op ⦋0⦌) c') η₁) :
    ∃ (wa : FT ≅ FT₁) (wb : fo ≅ fo₁) (a : m ≅ l) (b : m' ≅ l'),
      (HoPoint.edgeHom (p := m.point) (q := m'.point) k' hm hm' : m ⟶ m') ≫ b.hom =
          a.hom ≫ (HoPoint.edgeHom (p := l.point) (q := l'.point) k hl hl' : l ⟶ l') ∧
        wa.hom ▷ m ≫ (ω₁.inv ▷ m ≫ U ≫ η₁.hom) =
          (FT ◁ a.hom ≫ ω.inv ▷ l ≫ V ≫ η.hom) ≫ wb.hom ∧
        wa.hom ▷ m' ≫ U' = (FT ◁ b.hom ≫ V') ≫ wb.hom := by
  subst hc hc' hk hk'
  let R := fun j : Fin 2 ↦ D.squareRow j ≫ D.curve 1
  have hR : ∀ j d, (F.obj (lineIndex 1 ⦋1⦌)).δ d ((R j).app (op ⦋1⦌) z) =
      (R j).app (op ⦋0⦌) ((D.Pins 1 1).δ d z) :=
    fun j d ↦ (SSet.δ_naturality_apply _ d z).symm
  have hcol : ∀ (v d : Fin 2), (D.squareColumn v).app (op ⦋0⦌) ((D.Pins 1 1).δ d z) =
      (D.Pins 0 1).δ d ((D.squareColumn v).app (op ⦋1⦌) z) :=
    fun v d ↦ SSet.δ_naturality_apply _ d z
  rw [← hR] at hV hV' hU hU'
  rw [hcol] at hω hω₁ hη hη₁
  refine exists_outerValues hW hu (fun j ↦ (R j).app (op ⦋1⦌) z) (fun j ↦ ?_)
    (SSet.δ_naturality_apply _ 1 z).symm (SSet.δ_naturality_apply _ 0 z).symm hl hl' hm hm'
    hV hV' hU hU' ω ω₁ η η₁ (fun w w' hw hw' ↦ ?_) (fun w w' hw hw' ↦ ?_)
  · refine Eq.trans ?_ (D.imageAt_fst ((D.squareRow j).app (op ⦋1⦌) z))
    rw [D.fst_pinMap_app, faceAt_id]
  · refine IsTransport.natural D hW hu hZ hω hω₁ ?_ ?_
    · rw [squareColumn_curve, squareColumn_fst]
      exact hw
    · rw [squareColumn_curve, squareColumn_fst]
      exact hw'
  · refine IsTransport.natural D hW hu hZ hη hη₁ ?_ ?_
    · rw [squareColumn_curve, squareColumn_fst]
      exact hw
    · rw [squareColumn_curve, squareColumn_fst]
      exact hw'

end FusionFieldTheory.Extension.RowMembers
