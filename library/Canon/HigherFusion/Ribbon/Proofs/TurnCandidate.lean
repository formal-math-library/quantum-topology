import Canon.HigherFusion.Ribbon.Proofs.SectionTurns
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GapTwist
import Canon.Lemmas.HigherFusion.Ribbon.TwistedSections

/-!
# The candidate for the lift of the turn

At an element of a cell with one gap the path of the turn in a section on framed pictures, followed
by the inverse of `θ` on the unit squares, is the candidate for the lift of the turn.  A lift at an
element of any cell is asked to agree with the candidates along every operator from a cell with one
gap and one height.

## Main definitions

* `HigherFusion.GapTurning.elementPath`: the path at an element.
* `HigherFusion.turnCandidate`: the candidate.
* `HigherFusion.IsTurn`: agreement with the candidates.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite HigherBord

noncomputable section

namespace HigherFusion

open PseudoSection in
/-- The path of the turn at an element, through its first vertex. -/
def GapTurning.elementPath {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
    {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M)) {c : BoxCell}
    (hc : HasOneGap c) (y : P.obj (op c)) : φ.val y ≅ φ.val (T.shift.app (op c) y) :=
  φ.vertexLift y 0 ≪≫ T.path φ hc 0 (vertexOf y 0) ≪≫
    eqToIso (congrArg (φ.paramVal (OrderHom.const (Fin 1) 0))
      (NatTrans.naturality_apply T.shift
        (restrictOperator c.cell (OrderHom.const (Fin 1) 0)).op y)) ≪≫
      (φ.vertexLift (T.shift.app (op c) y) 0).symm

/-- A cell with one gap and one height has one gap. -/
theorem hasOneGap_of_len {c : BoxCell} (hc : c.cell.len = ![1, 1, 0]) : HasOneGap c :=
  fun i hi => by
    rw [hc]
    fin_cases i <;> first | rfl | exact absurd rfl hi

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)
  {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E))

/-- **The candidate**: the path of the turn, then the inverse of `θ`. -/
def turnCandidate {c : BoxCell} (hc : HasOneGap c) (y : (framedSet X).obj (op c)) :
    σ.obj y ⟶ σ.obj ((turnShift X).app (op c) y) :=
  ((framedTurning X).elementPath (M := gridDiagram E) σ hc y).hom ≫ gridDiagram.gapTwist
    (k := op (BoxCell.toIndex.obj c)) θ.symm
    (σ.obj ((turnShift X).app (op c) y))

/-- A morphism to the value at the shifted element agrees with the candidates along every operator
from a cell with one gap and one height. -/
def IsTurn {e : BoxCell} (x : (framedSet X).obj (op e))
    (T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)) : Prop :=
  ∀ ⦃c : BoxCell⦄ (hc : c.cell.len = ![1, 1, 0]) (u : c ⟶ e),
    Conjugate (((cellGroupoids E).map u.op).toFunctor.map T ≫
        (σ.iso u.op ((turnShift X).app (op e) x)).hom)
      ((σ.iso u.op x).hom ≫ turnCandidate θ σ (hasOneGap_of_len hc) ((framedSet X).map u.op x))

end HigherFusion

end
