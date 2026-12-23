/-
Idle edges between marks in one path component.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation

/-!
# Idle edges between marks in one path component

Two marks in one path component are joined by an invertible 1-morphism over a degenerate edge.

* `FusionFieldTheory.Extension.exists_isInvertible_idle`: the 1-morphism.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart SSet.modelCategoryQuillen

namespace FusionFieldTheory.Extension

universe u

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **An invertible 1-morphism over a degenerate edge** joins two marks in one component. -/
theorem exists_isInvertible_idle {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (h : SSet.π₀.mk a.mark = SSet.π₀.mk b.mark) :
    ∃ j : a ⟶ b, IsInvertible j ∧
      mapPoint (pinnedι Y) j.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) a.mark := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h.symm
  obtain ⟨γ', h₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint b.mark) 1 γ.edge (γ.src_eq.trans (mapPoint_pinnedι_pinPoint b.mark).symm)
  let y : levelPoint (pinned Y) 0 := ((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ'
  have hy : mapPoint (pinnedι Y) y = a.mark :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  have hm : markOf (pinnedMark Y) y = b.mark :=
    (IsMarked.mark_eq_of_π₀_eq (pinnedMark Y) (SSet.π₀.sound (SSet.Edge.mk γ' h₁ rfl)).symm).trans
      (markOf_pinPoint b.mark)
  obtain ⟨p, p', i, i', hp, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (y := pinPoint a.mark) (y' := y) (a := a) (a' := b)
    ((mapPoint_pinnedι_pinPoint a.mark).trans hy.symm) (markOf_pinPoint a.mark) hm
  exact ⟨p, ⟨p', i, i'⟩, hp.1.trans (congrArg (levelMap _) (mapPoint_pinnedι_pinPoint a.mark))⟩

end FusionFieldTheory.Extension
