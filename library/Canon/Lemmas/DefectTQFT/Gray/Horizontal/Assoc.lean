/-
Associativity of horizontal composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.Units

/-!
# Horizontal composition is associative

Either bracketing, filled, is in normal form in three cells of spheres side by side, hence both
are equal.

## Main results

* `DefectTQFT.Presentation.hcomp_assoc`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g h i : SurfaceWord A.data a b}
  (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

/-- Three pictures side by side are bracketed in either way. -/
theorem besideMark_besideMark {α : Type*} (G₀ G₁ G₂ : (Fin 3 → ℝ) → α) :
    besideMark 1 0 G₀ (besideMark 1 0 G₁ G₂) = besideMark 1 1 (besideMark 1 0 G₀ G₁) G₂ := by
  have e : (Pi.single 1 2 : Fin 3 → ℝ) + Pi.single 1 2 = Pi.single 1 4 := by
    rw [← Pi.single_add]; norm_num
  funext r
  simp only [besideMark, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, Pi.sub_apply,
    Pi.single_eq_same, sub_sub, e]
  norm_num
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- Three parts side by side are bracketed in either way. -/
theorem besidePart_besidePart (R₀ R₁ R₂ : Set (Fin 3 → ℝ)) :
    besidePart 1 0 R₀ (besidePart 1 0 R₁ R₂) = besidePart 1 1 (besidePart 1 0 R₀ R₁) R₂ := by
  have e : (Pi.single 1 2 : Fin 3 → ℝ) + Pi.single 1 2 = Pi.single 1 4 := by
    rw [← Pi.single_add]; norm_num
  ext r
  simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add,
    Pi.sub_apply, Pi.single_eq_same, sub_sub, e]
  norm_num
  constructor
  · rintro (⟨h, ⟨h', hr⟩ | ⟨h', hr⟩⟩ | ⟨h, hr⟩)
    · exact .inl ⟨by linarith, hr⟩
    · exact .inr ⟨by linarith, .inl ⟨h, hr⟩⟩
    · exact .inr ⟨by linarith, .inr ⟨h, hr⟩⟩
  · rintro (⟨h, hr⟩ | ⟨h, ⟨h', hr⟩ | ⟨h', hr⟩⟩)
    · exact .inl ⟨by linarith, .inl ⟨by linarith, hr⟩⟩
    · exact .inl ⟨h', .inr ⟨by linarith, hr⟩⟩
    · exact .inr ⟨h', hr⟩

include hglyph in
/-- Horizontal composition is associative. -/
theorem Presentation.hcomp_assoc (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    (W W' : StepSequence G h i)
    (e : P.sphere ((X.comp Y).comp W) ((X'.comp Y').comp W') =
      P.sphere (X.comp (Y.comp W)) (X'.comp (Y'.comp W'))) :
    ((P.hcomp X X' Y Y').toHom ▷ P.sphere W W') ≫
        (P.hcomp (X.comp Y) (X'.comp Y') W W').toHom ≫ eqToHom e =
      (α_ _ _ _).hom ≫ (P.sphere X X' ◁ (P.hcomp Y Y' W W').toHom) ≫
        (P.hcomp X X' (Y.comp W) (Y'.comp W')).toHom := by
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X, X']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Y, Y']
  obtain ⟨η₃, hη₃, -, hm₃⟩ := exists_hasMargin (glyph := glyph) [W, W']
  obtain ⟨η₄, hη₄', -, hm₄⟩ := exists_hasMargin (glyph := glyph) [X.comp Y, X'.comp Y']
  obtain ⟨η₅, hη₅, -, hm₅⟩ := exists_hasMargin (glyph := glyph) [Y.comp W, Y'.comp W']
  set η := min η₁ (min η₂ (min η₃ (min η₄ η₅))) with hdef
  have hη₀ : 0 < η := lt_min hη₁ (lt_min hη₂ (lt_min hη₃ (lt_min hη₄' hη₅)))
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have hX := hm₁ η (by grind) X (by simp)
  have hX' := hm₁ η (by grind) X' (by simp)
  have hY := hm₂ η (by grind) Y (by simp)
  have hY' := hm₂ η (by grind) Y' (by simp)
  have hW := hm₃ η (by grind) W (by simp)
  have hW' := hm₃ η (by grind) W' (by simp)
  have hXY := hm₄ η (by grind) (X.comp Y) (by simp)
  have hXY' := hm₄ η (by grind) (X'.comp Y') (by simp)
  have hYW := hm₅ η (by grind) (Y.comp W) (by simp)
  have hYW' := hm₅ η (by grind) (Y'.comp W') (by simp)
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  have h0 := isColumnTime_cellCoord hη₀ hη
  obtain ⟨F₀, -, hF₀⟩ := exists_gridFrame one_pos one_pos ha h0 ha
  obtain ⟨τ₁, F₁, hτ₁, hF₁, -, -, h₁⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hX' hY hY'
  obtain ⟨-, F₁', -, -, -, -, o₁⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hXY hXY' hW hW'
  obtain ⟨τ₂, F₂, hτ₂, hF₂, -, -, h₂⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hY hY' hW hW'
  obtain ⟨-, F₂', -, -, -, -, o₂⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hX' hYW hYW'
  have e3 : (![1, 3, 1] : Fin 3 → ℝ) = ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] := by norm_num
  have dX := isCellData_sphereCell glyph X X' fun x => ((P.sphereChart X X').toHomeomorph x).2
  have dY := isCellData_sphereCell glyph Y Y' fun x => ((P.sphereChart Y Y').toHomeomorph x).2
  have dW := isCellData_sphereCell glyph W W' fun x => ((P.sphereChart W W').toHomeomorph x).2
  have dXY := dX.beside dY (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  have dYW := dY.beside dW (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  rw [e3] at h₁ h₂
  simp only [Nat.cast_zero, mul_zero, zero_add] at dXY dYW
  have hL := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph (X.comp Y) (X'.comp Y'))
    (isRegularPicture_sphereMark glyph hglyph (X.comp Y) (X'.comp Y')).steady
    (isTame_sphereMark glyph hglyph W W') (isRegularPicture_sphereMark glyph hglyph W W').steady
    one_pos one_pos ha ha ha' ha' hτ₁ h0 hF₁ hF₀ o₁ (fun r _ => rfl) h₁ dXY
    (isFrameNormal_id_grid hglyph hη₀ hη hW hW' (P.sphereChart W W') hF₀) dW
  have hR := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph X X') (isRegularPicture_sphereMark glyph hglyph X X').steady
    (isTame_sphereMark glyph hglyph (Y.comp W) (Y'.comp W'))
    (isRegularPicture_sphereMark glyph hglyph (Y.comp W) (Y'.comp W')).steady
    one_pos one_pos ha ha ha' ha' h0 hτ₂ hF₀ hF₂ o₂ (fun r _ => rfl)
    (isFrameNormal_id_grid hglyph hη₀ hη hX hX' (P.sphereChart X X') hF₀) dX h₂ dYW
  have hL' := hL.comp_eqToHom (StepSequence.comp_assoc X Y W) (StepSequence.comp_assoc X' Y' W') e
  have hR' := hR.associator
  have d := dX.beside dYW (i := 1) (n := 1) (m := 0) (hi := ![1, 5, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  have e2 : (Pi.single 1 2 : Fin 3 → ℝ) + Pi.single 1 2 = Pi.single 1 4 := by
    rw [← Pi.single_add]; norm_num
  have d' := dXY.beside dW (i := 1) (n := 0) (m := 1) (hi := ![1, 5, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  norm_num at hL' hR' d d'
  simp only [besideMark_besideMark, besidePart_besidePart] at hL'
  have eπ : tensorPlace (fun x =>
      tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        (fun x => ((P.sphereChart Y Y').toHomeomorph x).1) x + Pi.single 1 2)
        (fun x => ((P.sphereChart W W').toHomeomorph x).1) =
      tensorPlace (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 4)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart W W').toHomeomorph x).1 := by
    refine congrArg (fun t => tensorPlace t _) ?_
    refine (comp_tensorPlace (fun r => r + Pi.single 1 2) _ _).trans ?_
    simp only [add_assoc, e2]
  refine hL'.unique ?_ d.cell d.part d'.place
  rw [eπ]
  exact hR'

end DefectTQFT

end
