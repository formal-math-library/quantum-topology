import Canon.Lemmas.DefectTQFT.Gray.Bend.ClosedBalls
import Canon.Lemmas.DefectTQFT.Gray.Bend.Balls
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The coevaluation of an identity

The valley of a diagram without steps is the cube over straight surfaces, so the coevaluation of
an identity and the identity ball are in normal form in one picture along one frame.

## Main results

* `DefectTQFT.DualPresentation.coevBall_id`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}

/-- A frame of the unit cube that moves points inside the margins only. -/
theorem exists_marginFrame {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 ∧
      ∀ q i, marginClamp η (F q i) = marginClamp η (q i) := by
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F, hF, hFq⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  rw [show (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 from funext fun i => by
    fin_cases i <;> simp] at hF
  exact ⟨F, hF, fun q i => by
    fin_cases i <;> simp [hFq, gridPoint, marginClamp_cellCoord hη₀.le hη]⟩

namespace DualPresentation

variable (P : DualPresentation A)

/-- The coevaluation of an identity is its identity ball. -/
theorem coevBall_id {a b : A.data.D3} (f : SurfaceWord A.data a b) :
    let B := P.dualGrayBordisms
    ∀ e : B.sphere (B.id₂ f) (B.comp₂ (B.dagger (B.id₂ f)) (B.id₂ f)) =
        B.sphere (B.id₂ f) (B.id₂ f),
      B.coevBall (B.id₂ f) ≫ eqToHom e = B.idBall (B.id₂ f) := by
  intro B e
  rw [show eqToHom e = 𝟙 _ from rfl]
  refine (Category.comp_id _).trans ?_
  set X : FoldedSequence f f := .nil
  obtain ⟨η₀, hη₀, hη₈, hc⟩ := P.exists_isFrameNormal_coevBall X
  obtain ⟨ξ, hξ₀, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  have h0 : 0 < min η₀ ξ := lt_min hη₀ hξ₀
  obtain ⟨F, hF, hFη⟩ := exists_marginFrame h0 ((min_le_left _ _).trans (by linarith))
  have hcoev := hc _ h0 (min_le_left _ _) F hF hFη fun _ => 0
  have hid := P.toPresentation.isFrameNormal_idBall_margin FoldedLabel.isLineOrTurn_glyph X h0
    ((min_le_left _ _).trans (by linarith)) (hX _ (min_le_right _ _)) hF hFη fun _ => 0
  rw [show coevMark X = productMark FoldedLabel.glyph X from funext fun q => by
    show (if q 1 ≤ 1 / 2 then f.drawing (q 0) else (f.drawing (q 0)).reverseLine) = f.drawing (q 0)
    erw [SurfaceWord.reverseLine_drawing_eq, ite_self]] at hcoev
  refine IsFramedNormal.unique ⟨F, hcoev⟩ ⟨F, hid⟩ (fun r => ?_)
    (fun r hr => absurd (mem_univ r) hr) fun x => isEmpty_empty.elim x
  exact X.drawing_clamp FoldedLabel.glyph (r 0) (r 1)

end DualPresentation

end DefectTQFT

end
