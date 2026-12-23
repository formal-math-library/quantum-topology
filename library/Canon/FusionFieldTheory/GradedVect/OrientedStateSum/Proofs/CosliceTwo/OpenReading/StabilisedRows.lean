/-
The ends of rows of stabilised lines at cuts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutShift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConstantSection

/-!
# Rows of stabilised cuts

The stabilised lines have, at the line of a planar surface cut at four values, the row of the
closed cell of the stabilised cut, read by the map of the stabilised theory.  Restricted to one
colour the coloured stabilised lines are those lines.

## Main results

* `FusionFieldTheory.CosliceTwo.oneColour_comp_stabiliseTruncated`: one colour stabilises alike.
* `FusionFieldTheory.CosliceTwo.exists_stabilisedRow_cut`: **rows at cuts are stabilised cuts.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Bundle
open HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Stabilise
open FusionFieldTheory.Handles.Tower (cutSteps stabiliseCut appendZero_cutSteps)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΞ : IsStabilisingIso Ξ)

/-- Surfaces of one colour stabilise as their surfaces. -/
theorem oneColour_comp_stabiliseTruncated (b : B) :
    PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫
        stabiliseTruncated 2 2 (colourStabilisation B Ξ)
          (isStabilisingIso_colourStabilisation B hΞ) =
      stabiliseTruncated 2 2 Ξ hΞ := by
  rw [← planarForget_comp_stabiliseTruncated hΞ, ← Category.assoc,
    PBordStrGamma.oneColour_comp_forgetColour, Category.id_comp]

/-- The index of cells over four values, as an index of closed cells. -/
def cutRowIndex : cutSteps ⟶ (cellIndexFunctor 1 2).obj (⦋3⦌, ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => 𝟙 ⦋3⦌
    | 1 => 𝟙 ⦋0⦌

/-- The row index at a cut is the index of stabilised cuts. -/
theorem cutRowIndex_comp_rowEndIndex :
    loopIndexMap 1 (n := 2) cutRowIndex ≫ rowEndIndex ⦋3⦌ ⦋0⦌ (𝟙 ⦋3⦌) =
      eqToHom appendZero_cutSteps.symm :=
  funext fun i ↦ by
    rw [Functor.eqToHom_proj]
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)} (ψ : oriented E' ⟶ G)

/-- **The row of stabilised lines at a cut is the closed cell of the stabilised cut.** -/
theorem exists_stabilisedRow_cut (q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌)
    (hq : closedCells.HasUnitFaces 1 (n := 1) (planar E) (lineLevel ⦋3⦌) q) (f : ⦋0⦌ ⟶ ⦋3⦌)
    (hf : IsBelow f (𝟙 ⦋3⦌)) :
    ∃ h' : closedCells.HasUnitFaces 1 (n := 2) (oriented E') cutSteps
        ((stabiliseCut hΞ).app (op ⦋0⦌) q),
      ((closedCells 1 (n := 2) G).map cutRowIndex.op).app (op ⦋0⦌)
          (((gammaLines (stabiliseTruncated 2 2 Ξ hΞ ≫ Functor.whiskerRight ψ (truncation 2 1)) ≫
              hubRows (G.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋3⦌) ≫
            rectCell (G.map (SegalGamma.unitHom (1 : ℕ))) f (𝟙 ⦋3⦌) hf).app (op ⦋0⦌)
              (lineCell (planar E) q hq)) =
        ((closedCellsMap 1 (n := 2) ψ).app (op cutSteps)).app (op ⦋0⦌)
          (closedCells.ofCell 1 (n := 2) (oriented E') cutSteps
            ((stabiliseCut hΞ).app (op ⦋0⦌) q) h') := by
  let O := oriented E'
  let φ := stabiliseTruncated 2 2 Ξ hΞ ≫ Functor.whiskerRight ψ (truncation 2 1)
  let st := (((stabiliseTruncated 2 2 Ξ hΞ).app (1 : ℕ)).app
    (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) q
  have hst : closedCells.HasUnitFaces 1 (n := 1) (O ⋙ truncation 2 1) (lineLevel ⦋3⦌) st :=
    closedCells.HasUnitFaces.app (k := 1) (n := 1) (stabiliseTruncated 2 2 Ξ hΞ) hq
  have hcut : ((O.obj (1 : ℕ)).map (loopIndexMap 1 (n := 2) cutRowIndex).op).app (op ⦋0⦌)
      (((O.obj (1 : ℕ)).map (rowEndIndex ⦋3⦌ ⦋0⦌ (𝟙 ⦋3⦌)).op).app (op ⦋0⦌) st) =
      (stabiliseCut hΞ).app (op ⦋0⦌) q := by
    have e : (O.obj (1 : ℕ)).map (rowEndIndex ⦋3⦌ ⦋0⦌ (𝟙 ⦋3⦌)).op ≫
        (O.obj (1 : ℕ)).map (loopIndexMap 1 (n := 2) cutRowIndex).op =
        (O.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_cutSteps)) := by
      rw [← Functor.map_comp, ← op_comp, cutRowIndex_comp_rowEndIndex, eqToHom_op]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) st
  have h₀ := (hasUnitFaces_rowEnd O (a := ⦋0⦌) (𝟙 ⦋3⦌) st hst).map_loopIndexMap cutRowIndex
  rw [hcut] at h₀
  refine ⟨h₀, ?_⟩
  have hc : ∀ (p p' : ((G.obj (1 : ℕ)).obj (op (loopIndex 1 (n := 2) cutSteps))) _⦋0⦌) hp hp',
      p = p' → closedCells.ofCell 1 (n := 2) G cutSteps p hp =
        closedCells.ofCell 1 (n := 2) G cutSteps p' hp' := by
    rintro p p' hp hp' rfl
    rfl
  rw [closedCellsMap_app_ofCell]
  refine Eq.trans (congrArg (((closedCells 1 (n := 2) G).map cutRowIndex.op).app (op ⦋0⦌))
    (Eq.trans ?_ (rectCell_hubRows_lineCell G f (𝟙 ⦋3⦌) hf _
      (closedCells.HasUnitFaces.app (k := 1) (n := 1) φ hq)))) ?_
  · exact congrArg (((hubRows (G.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋3⦌) ≫
      rectCell (G.map (SegalGamma.unitHom (1 : ℕ))) f (𝟙 ⦋3⦌) hf).app (op ⦋0⦌))
        (gammaLines_app_lineCell φ q hq)
  rw [closedCells.map_ofCell]
  refine hc _ _ _ _ ?_
  rw [← hcut]
  have hn : ∀ {K L} (θ : L ⟶ K) (t : ((O.obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      ((G.obj (1 : ℕ)).map θ.op).app (op ⦋0⦌) (((ψ.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) t) =
        ((ψ.app (1 : ℕ)).app (op L)).app (op ⦋0⦌) (((O.obj (1 : ℕ)).map θ.op).app (op ⦋0⦌) t) :=
    fun θ t ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ψ.app (1 : ℕ)).naturality θ.op) (op ⦋0⦌)) t).symm
  exact (congrArg _ (hn _ _)).trans (hn _ _)

end FusionFieldTheory.CosliceTwo
