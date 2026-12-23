/-
Boundaries, values and transports at simplices of pinned members.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints
import Canon.FusionFieldTheory.Proofs.Extension.TransportSquare

/-!
# Boundaries and values at pinned members

At each pinned vertex there is one boundary into its mark. Pinned rows have values between the
boundaries at their ends and pinned columns have transports between those at theirs.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_boundaryHom`: boundaries as 1-morphisms.
* `FusionFieldTheory.Extension.RowMembers.exists_rowValue_pins`: values on pinned rows.
* `FusionFieldTheory.Extension.RowMembers.exists_transport_pins`: transports along pinned columns.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m : ℕ}
  (D : RowMembers φ m) {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)

/-- The value of the boundaries at a pinned vertex is a boundary. -/
theorem isBoundary_boundary (x : (D.Pins 0 0) _⦋0⦌) :
    IsBoundary W u ((D.curve 0).app (op ⦋0⦌) x)
      ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x)
      ((D.boundary hW hu).app (op ⦋0⦌) x) := by
  have hb := D.isPinnedBox_boundary hW hu 0 x
  rw [show (SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x = u from
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).map θ.op u)
      (Subsingleton.elim _ (𝟙 _))).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)] at hb
  exact hb

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}

/-- **The boundary at a pinned vertex as a 1-morphism into its mark.** -/
theorem exists_boundaryHom (hue : markOf (pinnedMark _) u = e.mark) (x : (D.Pins 0 0) _⦋0⦌)
    (hx : columnMark ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) x) = a.mark) :
    ∃ P : e ⟶ a, P.edge = (D.boundary hW hu).app (op ⦋0⦌) x := by
  obtain ⟨P, hP⟩ := exists_isBoundary (a := a) hW hu hue (D.imageAt_fst x) hx
  exact ⟨P, (D.boundary_eq_of_isBoundary hW hu hP).symm⟩

/-- **Values on pinned rows.** -/
theorem exists_rowValue_pins (z : (D.Pins 1 0) _⦋0⦌) {R : a ⟶ b}
    (hR : R.edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) z) {P : e ⟶ a} {Q : e ⟶ b}
    (hP : P.edge = (D.boundary hW hu).app (op ⦋0⦌)
      ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z))
    (hQ : Q.edge = (D.boundary hW hu).app (op ⦋0⦌)
      ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z)) :
    ∃ V : P ≫ R ⟶ Q, IsRowValue W u ((D.curve 1).app (op ⦋0⦌) z) V := by
  have hb : ∀ v, IsBoundary W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      ((D.curve 1).app (op ⦋0⦌) z)) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) R.edge)
      ((D.boundary hW hu).app (op ⦋0⦌)
        ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z)) := fun v ↦ by
    have h := D.isBoundary_boundary hW hu
      ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋0⦌) z)
    rw [D.curve_pinMap, D.fst_pinMap_app, ← hR] at h
    convert h using 2
    exact (congrArg (fun t ↦ t.app (op ⦋0⦌) (faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) R.edge))
      ((pinned (labelCells M m) _⦋0⦌).map_id (op ⦋0⦌))).symm
  refine exists_isRowValue hW hu ?_ ?_ ?_
  · rw [hR]
    exact D.imageAt_fst z
  · rw [show startOf R.edge = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) R.edge from
      congrArg (levelMap · R.edge) (by decide), hP]
    exact hb 0
  · rw [show endOf R.edge = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) R.edge from
      congrArg (levelMap · R.edge) (by decide), hQ]
    exact hb 1

/-- **Transports along pinned columns.** -/
theorem exists_transport_pins (hF : Canon.IsInjectivelyFibrant M) (c : (D.Pins 0 1) _⦋0⦌)
    {P Q : e ⟶ a} (hP : P.edge = (D.boundary hW hu).app (op ⦋0⦌) ((D.colEnd 0).app (op ⦋0⦌) c))
    (hQ : Q.edge = (D.boundary hW hu).app (op ⦋0⦌) ((D.colEnd 1).app (op ⦋0⦌) c)) :
    ∃ ω : P ≅ Q, D.IsTransport hW hu hM hF c ω :=
  D.exists_isTransport hW hu hM hF c (hP ▸ D.isBoundary_boundary hW hu _)
    (hQ ▸ D.isBoundary_boundary hW hu _)

end FusionFieldTheory.Extension.RowMembers
