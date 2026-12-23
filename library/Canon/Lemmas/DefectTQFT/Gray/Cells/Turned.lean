import Canon.Lemmas.DefectTQFT.Gray.Cells.Collar
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# The frame of a turned product

The product on a diagram with the bottom of the end turned by a map supported in a smaller
square: a homeomorphism of the cube that in the shell takes the flat picture of the sphere to the
product and on the boundary is the turn.

## Main results

* `DefectTQFT.exists_turnedFrame`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The frame of the product on a diagram with the bottom turned. -/
theorem exists_turnedFrame {Z Z' : FoldedSequence f g} {τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ}
    (hc : 0 < c) (hτ : IsDiagramMap τ Z' Z)
    (hτf : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → τ p = p) :
    ∃ (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (δ : ℝ) (ν : (Fin 3 → ℝ) → Mark D.Label),
      IsPiecewiseAffine F ∧ IsPiecewiseAffine F.symm ∧
      F '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} ∧
      0 < δ ∧ δ ≤ 1 / 4 ∧ IsFlat δ ν ∧
      EqOn ν (sphereMark FoldedLabel.glyph Z' Z) cubeBoundary ∧
      IsRegularPicture ν {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} ∧
      KeepsMarks F {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} ν
        (productMark FoldedLabel.glyph Z) ∧
      ∀ p ∈ cubeBoundary,
        F p = turnFace true (Homeomorph.refl (ℝ × ℝ)) (turnFace false τ p) := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Z', Z]
  have hZ := hm η le_rfl Z (by simp)
  have hZ' := hm η le_rfl Z' (by simp)
  have hδ₁ : min c (η / 2) ≤ c := min_le_left _ _
  have hδ₂ : min c (η / 2) ≤ η / 2 := min_le_right _ _
  have hδ₀ : 0 < min c (η / 2) := lt_min hc (half_pos hη₀)
  obtain ⟨T, hT, hT', hlev, -, -, hfix, hturn, -, hreg, kT⟩ := exists_shellTurn hτ
    (φ' := Homeomorph.refl _) (IsDiagramMap.refl (X := Z) (Y := Z) fun _ _ => rfl) hZ' hZ hZ
    (by linarith) hδ₀ (δ := min c (η / 2)) (by linarith)
    (fun p hp => hτf p (hp.imp (fun h h' => h ⟨hδ₁.trans_lt h'.1, by linarith [h'.2]⟩)
      fun h h' => h ⟨hδ₁.trans_lt h'.1, by linarith [h'.2]⟩))
    (fun _ _ => rfl) fun W => W.isRegularPicture FoldedLabel.glyph hglyph
  refine ⟨T, _, _, hT, hT', Set.ext fun q => ⟨fun ⟨r, hr, e⟩ => e ▸
      (switch_cube_iff hfix hlev hδ₀.le r).2 hr, fun hq => ⟨T.symm q,
      (switch_cube_iff hfix hlev hδ₀.le _).1 ((T.apply_symm_apply q).symm ▸ hq),
      T.apply_symm_apply q⟩⟩, hδ₀, by linarith,
    (hZ'.isFlat (by linarith)).heightSwitch (hZ.isFlat (by linarith)) (by linarith)
      (by linarith),
    fun p hp => sphereMark_eq_heightSwitch hη₀.le (by linarith) hZ' hZ hp rfl rfl
      (fun h => by linarith) fun h => by linarith,
    hreg, kT, hturn⟩

end DefectTQFT

end
