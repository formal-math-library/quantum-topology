import Canon.CobordismLow.Framed.CellUnion
import Canon.Lemmas.Bicategory.OneSidedZigzag
import Canon.Lemmas.CobordismLow.Pullback.Cells

/-!
# Adjoints of framed 1-bordisms

Every framed 1-bordism has a right and a left adjoint in the framed bordism bicategory: itself run
backwards in time, with its framing turned by half a turn one way or the other.

## Main results

* `CobordismLow.FramedBordism.exists_adjoints`: the adjoints.
-/

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ : ℝ}

namespace FramedBordism

/-- A 1-bordism of positive length, turned around, is its right adjoint. -/
theorem nonempty_adjunction_rightDual (hM : M.IsCollared δ) :
    letI f : X ⟶ Y := M
    letI r : Y ⟶ X := M.rightDual hM
    Nonempty (f ⊣ r) := by
  have h : 0 ≤ 2 * M.length := by linarith [M.length_nonneg]
  obtain ⟨η, ε, s, s', h1, h2⟩ := exists_zigzags hM h
  exact Bicategory.nonempty_adjunction_of_zigzags
    (FramedTwoCell.shapeIso (FramedBordism.id X) (cylinder X _ h) rfl)
    (FramedTwoCell.shapeIso (cylinder Y _ h) (FramedBordism.id Y) rfl) h1 h2

/-- A 1-bordism of length zero is an identity. -/
theorem eq_id_of_length_eq_zero (M : FramedBordism X Y) (h : M.length = 0) :
    ∃ e : X = Y, M = e ▸ FramedBordism.id X := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  rw [h, zero_sub] at hY
  have hXY : ∀ u : Ambient, (u ∈ X.carrier ↔ u ∈ Y.carrier) ∧
      X.sheet.frame (0, (0, u)) = Y.sheet.frame (0, (0, u)) := fun u ↦ by
    have h1 := hX (0, (0, u)) hδ
    have h2 := hY (0, (0, u)) (show -δ < 0 by linarith)
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  obtain rfl : X = Y := by
    refine FramedPoints.ext (Finset.ext fun u ↦ (hXY u).1) (funext fun u ↦ funext fun i ↦ ?_)
    have h1 := congrFun (hXY u).2 i
    exact Prod.ext (congrArg (fun q : SurfaceSpace ↦ q.1) h1 :)
      (congrArg (fun q : SurfaceSpace ↦ q.2.1) h1 :)
  refine ⟨rfl, FramedBordism.ext h (FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_)⟩
  rcases lt_or_ge q.2.1 δ with hq | hq
  · exact hX q hq
  · exact hY q (show -δ < q.2.1 by linarith)

/-- Every framed 1-bordism has a right adjoint and a left adjoint. -/
theorem exists_adjoints {X Y : FramedPoints} (f : X ⟶ Y) :
    (∃ r, Nonempty (f ⊣ r)) ∧ ∃ l, Nonempty (l ⊣ f) := by
  let M : FramedBordism X Y := f
  rcases M.length_nonneg.eq_or_lt with h | h
  · obtain ⟨rfl, hf⟩ := eq_id_of_length_eq_zero M h.symm
    have hf' : f = 𝟙 X := hf
    subst hf'
    exact ⟨⟨𝟙 X, ⟨Bicategory.Adjunction.id X⟩⟩, 𝟙 X, ⟨Bicategory.Adjunction.id X⟩⟩
  · obtain ⟨δ, hM⟩ := exists_isCollared h
    refine ⟨⟨M.rightDual hM, nonempty_adjunction_rightDual hM⟩, M.leftDual hM, ?_⟩
    have h1 := nonempty_adjunction_rightDual (M := M.leftDual hM) (hM.backwards Real.cos_pi)
    have h2 : (M.leftDual hM).rightDual (hM.backwards Real.cos_pi) = f := rightDual_leftDual hM _
    exact h2 ▸ h1

end FramedBordism

end CobordismLow
