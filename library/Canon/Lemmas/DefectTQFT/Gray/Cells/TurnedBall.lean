import Canon.Lemmas.DefectTQFT.Gray.Realise.BallFrames
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallMarks
import Canon.Lemmas.DefectTQFT.Gray.Cells.Inverse
import Canon.Lemmas.DefectTQFT.Gray.Cells.Turned
import Canon.Lemmas.DefectTQFT.Gray.Cells.IdBall

import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedBall

/-!
# Turned products are balls

The product on a diagram with the bottom of the end turned by a map supported in a smaller square
is pictured by a closed ball, in every presentation: cells have inverse cells.

## Main results

* `DefectTQFT.exists_isCollarFrame_turned`, `DefectTQFT.DualPresentation.exists_turnedProduct`.
* `DefectTQFT.DualPresentation.IsCell.exists_inverse`.
-/

open Set CategoryTheory Filter

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The frame of the product on a diagram with the bottom of its end turned. -/
theorem exists_isCollarFrame_turned {Z Z' : FoldedSequence f g} {τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ}
    (hc : 0 < c) (hτ : IsDiagramMap τ Z' Z)
    (hτf : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → τ p = p) :
    ∃ F δ ν, IsCollarFrame (sphereMark FoldedLabel.glyph Z' Z) ![1, 1, 1]
        (productMark FoldedLabel.glyph Z) F δ ν ∧
      ∀ p ∈ cubeBoundary,
        F p = turnFace true (Homeomorph.refl (ℝ × ℝ)) (turnFace false τ p) := by
  obtain ⟨F, δ, ν, -, -, himg, h0, h4, hflat, hbd, hreg, hkeep, hturn⟩ :=
    exists_turnedFrame hc hτ hτf
  have hsub : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      cubeDepth q ≤ 2 * min (δ / 2) (1 / 8)} ⊆
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} :=
    fun q hq => ⟨hq.1, hq.2.trans (by linarith [min_le_left (δ / 2) (1 / 8)])⟩
  have hone : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
  have hI : Icc (0 : Fin 3 → ℝ) 1 = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q; simp [Pi.le_def, forall_and]
  refine ⟨F, min (δ / 2) (1 / 8), ν, ?_, hturn⟩
  exact
    { image_cube := by rw [hone, hI, himg]
      face := fun q hq i => by
        obtain ⟨π, hπ⟩ := mem_iUnion.1 (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq)
        have hP := facetPair_turnFace (isPiecewiseAffine_of_prismMap hτ.keeps.isPiecewiseAffine)
          (isPiecewiseAffine_of_prismMap (θ := τ.symm) hτ.keeps.isPiecewiseAffine_symm)
          hτ.outside π
        rw [hturn q hq, turnFace_refl, hone]
        exact ⟨fun e => (hP.map_mem (i, false) ⟨hπ, hπ.1, e⟩).2,
          fun e => (hP.map_mem (i, true) ⟨hπ, hπ.1, e⟩).2⟩
      pos := lt_min (half_pos h0) (by norm_num)
      le := min_le_right _ _
      flat := hflat.mono (le_min (by linarith) (by norm_num))
        ((min_le_left _ _).trans (by linarith)) h4
      eqOn := hbd
      keeps := hkeep.mono hsub
      volume := hreg.isTame.isVolume.mono hsub }

/-- The product on a diagram with the bottom of its end turned is a closed ball. -/
theorem DualPresentation.exists_turnedProduct (P : DualPresentation A) {Z Z' : FoldedSequence f g}
    {τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ} (hc : 0 < c) (hτ : IsDiagramMap τ Z' Z)
    (hτf : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → τ p = p) :
    ∃ t : DefectObj.empty D ⟶ P.sphere Z' Z,
      P.IsProductCell t Z τ (Homeomorph.refl _) := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrFold := FoldedLabel.isLineOrFold_glyph
  obtain ⟨F, δ, ν, hF, hturn⟩ := exists_isCollarFrame_turned hc hτ hτf
  obtain ⟨W, hW⟩ := exists_pictured_ball hglyph (P.sphereChart Z' Z) hF
    ((Z.isRegularPicture FoldedLabel.glyph hglyph.isLineOrTurn).mono (subset_univ _)).isBent
    (isSemilinear_productMark FoldedLabel.glyph Z)
    (fun p _ => hasLocalModel_of_product hglyph Z (R := Homeomorph.refl _)
      ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
      (Eventually.of_forall fun r => rfl)) fun _ => 0
  refine ⟨W.toHom, hτ, IsDiagramMap.refl fun _ _ => rfl, W, rfl, ?_⟩
  have hbox : boxWithHoles ![1, 1, 1] [] = {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q
    simp only [boxWithHoles, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      mem_ofPred_eq]
    exact forall_congr' fun i => by fin_cases i <;> rfl
  rw [hbox] at hW
  exact hW.congr_places (fun _ => rfl) fun x => hturn _ ((P.sphereChart Z' Z).toHomeomorph x).2

/-- A cell has an inverse cell. -/
theorem DualPresentation.IsCell.exists_inverse {P : DualPresentation A}
    (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) {X X' : FoldedSequence f g}
    {s : DefectObj.empty D ⟶ P.sphere X X'} (hs : P.IsCell s) :
    ∃ t, P.IsCell t ∧ P.dualGrayBordisms.vcompBalls s t = P.dualGrayBordisms.idBall X ∧
      P.dualGrayBordisms.vcompBalls t s = P.dualGrayBordisms.idBall X' :=
  hs.exists_inverse_of_turned hB fun hc hτ hτf => P.exists_turnedProduct hc hτ hτf

end DefectTQFT

end
