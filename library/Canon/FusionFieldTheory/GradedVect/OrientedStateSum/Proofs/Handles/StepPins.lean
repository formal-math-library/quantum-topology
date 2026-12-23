/-
A step of four vertices pinned, with invertible cells on its outer sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowPins

/-!
# The rows of a pinned step

A step over four vertices in the cells of a complete Segal space is pinned with given pins at the
two ends.  Its two ends are rows and it gives a cell between their families of faces, which is
invertible on a side whose edge is in the component of a degenerate one.

## Main results

* `FusionFieldTheory.Handles.isIso_at_ofEdge`: **sides that stand still.**
* `FusionFieldTheory.Handles.exists_pinnedStep`: **the rows of a step.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (isMarked_cells)

noncomputable section

namespace FusionFieldTheory.Handles

open CosliceTwo SimplexFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {N : ℕ}
  {x y : levelPoint (pinned Y) N}

/-- **A side of a pinned edge of rows over one in the component of a degenerate one gives an
invertible cell.** -/
theorem isIso_at_ofEdge (P : ((pinned Y _⦋N⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : edgeSource (pinned Y _⦋N⦌) P = x) (h₁ : edgeTarget (pinned Y _⦋N⦌) P = y)
    {p q : Fin (N + 1)} (hpq : p ≤ q) {z : levelPoint Y 1}
    (hz : SSet.π₀.mk (((Y.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋1⦌)).app
        (op ⦋0⦌) ((((pinnedι Y).app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) P)) =
      SSet.π₀.mk (((Y _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z)) :
    IsIso ((CellFamily.ofEdge (h := isMarked_pinned hrows hcols) P h₀ h₁).at_ hpq) := by
  dsimp only [CellFamily.ofEdge]
  refine CobordismLow.DimensionTwo.DualPart.isIso_edgeHom_of_π₀_mk_eq_σ hrows hcols _ _ _
    (x := z) (Eq.trans (congrArg SSet.π₀.mk ?_) hz)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((pinnedι Y).naturality (SimplexCategory.mkHom (twoChain hpq)).op) (op ⦋1⦌)) (op ⦋0⦌)) P

/-- **The rows of a step.** A step over four vertices with pins at its two ends is the edge
between two pinned rows with these pins, so it gives a cell between their families of faces,
invertible on each outer side whose edge is in the component of a degenerate one. -/
theorem exists_pinnedStep {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (e : (((X.cells 1) _⦋3⦌) _⦋1⦌) _⦋0⦌)
    (μ : Fin 4 → levelPoint (X.cells 1) 0) (π : Fin 4 → (Δ[1] ⟶ ((X.cells 1) _⦋0⦌) _⦋1⦌))
    (hπ₀ : ∀ v, v = 0 ∨ v = 3 → intervalVertex 0 ≫ π v =
      SSet.const (vertexOf (N := op ⦋3⦌) (a := op ⦋1⦌) e v))
    (hπ₁ : ∀ v, v = 0 ∨ v = 3 → intervalVertex 1 ≫ π v =
      SSet.const (degeneratePoint (op ⦋1⦌) (μ v)))
    {z₁ z₃ : levelPoint (X.cells 1) 1}
    (hz₁ : SSet.π₀.mk ((((X.cells 1).map (SimplexCategory.mkHom
        (twoChain (by decide : (0 : Fin 4) ≤ 1))).op).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk (((X.cells 1 _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z₁))
    (hz₃ : SSet.π₀.mk ((((X.cells 1).map (SimplexCategory.mkHom
        (twoChain (by decide : (2 : Fin 4) ≤ 3))).op).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk (((X.cells 1 _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z₃)) :
    ∃ (Q : VertexPaths (N := op ⦋3⦌) (a := op ⦋1⦌) e)
      (m : CellFamily (isMarked_cells hX)
        (ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌) (pinPoint Q)))
        (ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌) (pinPoint Q)))),
      (∀ v, v = 0 ∨ v = 3 → Q.mark v = μ v ∧ Q.path v = π v) ∧
        m = CellFamily.ofEdge (pinPoint Q) rfl rfl ∧
        IsIso (m.at_ (by decide : (0 : Fin 4) ≤ 1)) ∧
        IsIso (m.at_ (by decide : (2 : Fin 4) ≤ 3)) := by
  obtain ⟨Q, hQ⟩ := exists_vertexPaths hX e (fun v => v = 0 ∨ v = 3) μ π hπ₀ hπ₁
  refine ⟨Q, _, hQ, rfl,
    isIso_at_ofEdge (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      _ rfl rfl _ (z := z₁) ?_,
    isIso_at_ofEdge (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      _ rfl rfl _ (z := z₃) ?_⟩
  · exact (congrArg (fun t => SSet.π₀.mk ((((X.cells 1).map _).app (op ⦋1⦌)).app (op ⦋0⦌) t))
      (pinnedι_pinPoint Q)).trans hz₁
  · exact (congrArg (fun t => SSet.π₀.mk ((((X.cells 1).map _).app (op ⦋1⦌)).app (op ⦋0⦌) t))
      (pinnedι_pinPoint Q)).trans hz₃

end FusionFieldTheory.Handles
