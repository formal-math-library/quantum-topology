/-
The interchange of horizontal and vertical composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Rows
import Canon.Lemmas.DefectTQFT.Gray.Frame.VCompForm
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.Assoc

/-!
# The interchange of horizontal and vertical composition

Either side, filled, is in normal form in four cells of spheres in two columns and two rows, so
both are equal.

## Main results

* `DefectTQFT.besideMark_comm`, `DefectTQFT.besidePart_comm`, `DefectTQFT.exists_sharedTimes`.
* `DefectTQFT.Presentation.interchange`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Pictures beside each other along two axes are arranged in either order. -/
theorem besideMark_comm {α : Type*} {i j : Fin 3} (hij : i ≠ j) (n m : ℕ)
    (G₀₀ G₀₁ G₁₀ G₁₁ : (Fin 3 → ℝ) → α) :
    besideMark i n (besideMark j m G₀₀ G₀₁) (besideMark j m G₁₀ G₁₁) =
      besideMark j m (besideMark i n G₀₀ G₁₀) (besideMark i n G₀₁ G₁₁) := by
  funext r
  simp only [besideMark, Pi.sub_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    sub_zero, sub_right_comm r (Pi.single j (2 * (m : ℝ) + 2))]
  split_ifs <;> rfl

/-- Parts beside each other along two axes are arranged in either order. -/
theorem besidePart_comm {i j : Fin 3} (hij : i ≠ j) (n m : ℕ) (R₀₀ R₀₁ R₁₀ R₁₁ : Set (Fin 3 → ℝ)) :
    besidePart i n (besidePart j m R₀₀ R₀₁) (besidePart j m R₁₀ R₁₁) =
      besidePart j m (besidePart i n R₀₀ R₁₀) (besidePart i n R₀₁ R₁₁) := by
  ext r
  simp only [besidePart, mem_ofPred_eq, Pi.sub_apply, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne hij.symm, sub_zero, sub_right_comm r (Pi.single j (2 * (m : ℝ) + 2))]
  tauto

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- Times of horizontal composition of two rows that agree where the rows meet. -/
theorem exists_sharedTimes (X X' X'' : StepSequence G f g) (Y Y' Y'' : StepSequence G g h) :
    ∃ τ₁ τ₂ : ℝ × ℝ → ℝ, IsColumnTime 1 τ₁ ∧ IsColumnTime 1 τ₂ ∧
      (∀ y, τ₁ (y, 1) = τ₂ (y, 0)) ∧
      ((∀ x y z, z ≤ 1 / 4 → (X.comp Y).drawing glyph x y = X.columns glyph Y x (τ₁ (y, z))) ∧
        (∀ x y z, 3 / 4 ≤ z →
          (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ₁ (y, z))) ∧
        (∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') →
          τ₁ (y, z) = τ₁ (y, z')) ∧
        ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ z, τ₁ (y₀, z) ≤ 0 ∧ 3 ≤ τ₁ (1 - y₀, z)) ∧
      ((∀ x y z, z ≤ 1 / 4 → (X'.comp Y').drawing glyph x y = X'.columns glyph Y' x (τ₂ (y, z))) ∧
        (∀ x y z, 3 / 4 ≤ z →
          (X''.comp Y'').drawing glyph x y = X''.columns glyph Y'' x (τ₂ (y, z))) ∧
        (∀ y z z', (z ≤ 1 / 4 ∧ z' ≤ 1 / 4) ∨ (3 / 4 ≤ z ∧ 3 / 4 ≤ z') →
          τ₂ (y, z) = τ₂ (y, z')) ∧
        ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ z, τ₂ (y₀, z) ≤ 0 ∧ 3 ≤ τ₂ (1 - y₀, z)) := by
  obtain ⟨V, V1, V2, V3, V4, hV, -⟩ := StepSequence.exists_columnTime glyph X Y
  obtain ⟨V', V1', V2', V3', V4', hV', -⟩ := StepSequence.exists_columnTime glyph X' Y'
  obtain ⟨W, W1, W2, W3, W4, hW, -⟩ := StepSequence.exists_columnTime glyph X'' Y''
  obtain ⟨τ₁, h₁, b₁, t₁, z₁, y₁⟩ := exists_timeBetween V1 V2 V3 V4 V1' V2' V3' V4'
  obtain ⟨τ₂, h₂, b₂, t₂, z₂, y₂⟩ := exists_timeBetween V1' V2' V3' V4' W1 W2 W3 W4
  exact ⟨τ₁, τ₂, h₁, h₂, fun y => by rw [t₁ y 1 (by norm_num), b₂ y 0 (by norm_num)],
    ⟨fun x y z hz => by rw [b₁ y z hz, hV], fun x y z hz => by rw [t₁ y z hz, hV'], z₁, y₁⟩,
    ⟨fun x y z hz => by rw [b₂ y z hz, hV'], fun x y z hz => by rw [t₂ y z hz, hW], z₂, y₂⟩⟩

variable {glyph} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- Horizontal and vertical composition interchange. -/
theorem Presentation.interchange (X X' X'' : StepSequence G f g) (Y Y' Y'' : StepSequence G g h) :
    ((P.vcomp X X' X'').toHom ⊗ₘ (P.vcomp Y Y' Y'').toHom) ≫ (P.hcomp X X'' Y Y'').toHom =
      tensorμ _ _ _ _ ≫ ((P.hcomp X X' Y Y').toHom ⊗ₘ (P.hcomp X' X'' Y' Y'').toHom) ≫
        (P.vcomp (X.comp Y) (X'.comp Y') (X''.comp Y'')).toHom := by
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X, X', X'']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Y, Y', Y'']
  obtain ⟨η₃, hη₃, -, hm₃⟩ :=
    exists_hasMargin (glyph := glyph) [X.comp Y, X'.comp Y', X''.comp Y'']
  set η := min η₁ (min η₂ η₃)
  have hη₀ : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have hX := hm₁ η (by grind) X (by simp)
  have hX' := hm₁ η (by grind) X' (by simp)
  have hX'' := hm₁ η (by grind) X'' (by simp)
  have hY := hm₂ η (by grind) Y (by simp)
  have hY' := hm₂ η (by grind) Y' (by simp)
  have hY'' := hm₂ η (by grind) Y'' (by simp)
  have hXY := hm₃ η (by grind) (X.comp Y) (by simp)
  have hXY' := hm₃ η (by grind) (X'.comp Y') (by simp)
  have hXY'' := hm₃ η (by grind) (X''.comp Y'') (by simp)
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  have h0 := isColumnTime_cellCoord hη₀ hη
  obtain ⟨FX, hFX, vX⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη hX hX' hX''
  obtain ⟨FY, hFY, vY⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη hY hY' hY''
  obtain ⟨-, FO, -, -, -, -, o⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hX'' hY hY''
  have e1 : (![1, 1, 3] : Fin 3 → ℝ) = ![1, 2 * ((0 : ℕ) : ℝ) + 1, 3] := by norm_num
  -- cell data of a vertical composite
  have data : ∀ {c d : SurfaceWord A.data a b} (U U' U'' : StepSequence G c d),
      IsCellData ![1, 2 * ((0 : ℕ) : ℝ) + 1, 3]
        (besideMark 2 0 (sphereCell glyph U U') (sphereCell glyph U' U''))
        (besidePart 2 0 offCube offCube)
        (tensorPlace (fun x => ((P.sphereChart U U').toHomeomorph x).1)
          fun x => ((P.sphereChart U' U'').toHomeomorph x).1 + Pi.single 2 2) := by
    intro c d U U' U''
    have d₁ := (isCellData_sphereCell glyph U' U''
      fun x => ((P.sphereChart U' U'').toHomeomorph x).2).beside
      (isCellData_sphereCell glyph U U' fun x => ((P.sphereChart U U').toHomeomorph x).2)
      (i := 2) (n := 0) (m := 0) (hi := ![1, 2 * ((0 : ℕ) : ℝ) + 1, 3]) (by simp) (by simp)
      (by simp; norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
    refine ⟨d₁.cell, d₁.part, fun z => ?_⟩
    rcases exists_tensor_point _ _ z with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y z hy]
      have := ((P.sphereChart U U').toHomeomorph y).2.1
      refine ⟨fun i => (this i).1, fun i => ?_⟩
      have := this i
      fin_cases i <;> simp at this ⊢ <;> linarith
    · rw [tensorPlace_right y z hy]
      have := ((P.sphereChart U' U'').toHomeomorph y).2.1
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := this i; fin_cases i <;> simp at this ⊢ <;> linarith)
  rw [e1] at vX vY
  have hL := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph X X'') (isRegularPicture_sphereMark glyph hglyph X X'').steady
    (isTame_sphereMark glyph hglyph Y Y'') (isRegularPicture_sphereMark glyph hglyph Y Y'').steady
    one_pos three_pos ha isLineCoord_rows ha' (by norm_num) h0 h0 hFX hFY o (fun r _ => rfl)
    vX (data X X' X'') vY (data Y Y' Y'')
  -- the two rows of horizontal composites
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, glue, ⟨b₁, t₁, z₁, y₁, hy₁, hτy₁⟩, b₂, t₂, z₂, y₂, hy₂, hτy₂⟩ :=
    exists_sharedTimes glyph X X' X'' Y Y' Y''
  obtain ⟨F₁, -, hF₁⟩ := exists_gridFrame one_pos one_pos ha hτ₁ ha
  obtain ⟨F₂, -, hF₂⟩ := exists_gridFrame one_pos one_pos ha hτ₂ ha
  obtain ⟨Fv, hFv, v⟩ := exists_isFrameNormal_vcomp glyph hglyph P hη₀ hη hXY hXY' hXY''
  have k₁ := isFrameNormal_hcomp_of_time glyph hglyph P hη₀ hη hX hX' hY hY' hτ₁ b₁ t₁ z₁ hy₁
    hτy₁ hF₁
  have k₂ := isFrameNormal_hcomp_of_time glyph hglyph P hη₀ hη hX' hX'' hY' hY'' hτ₂ b₂ t₂ z₂
    hy₂ hτy₂ hF₂
  have e3 : (![1, 3, 1] : Fin 3 → ℝ) = ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] := by norm_num
  rw [e3] at k₁ k₂
  have row : ∀ (U U' : StepSequence G f g) (V V' : StepSequence G g h),
      IsCellData ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1]
        (besideMark 1 0 (sphereCell glyph V V') (sphereCell glyph U U'))
        (besidePart 1 0 offCube offCube)
        (tensorPlace (fun x => ((P.sphereChart U U').toHomeomorph x).1 + Pi.single 1 2)
          fun x => ((P.sphereChart V V').toHomeomorph x).1) := fun U U' V V' => by
    simpa using (isCellData_sphereCell glyph U U'
      fun x => ((P.sphereChart U U').toHomeomorph x).2).beside
      (isCellData_sphereCell glyph V V' fun x => ((P.sphereChart V V').toHomeomorph x).2)
      (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * ((1 : ℕ) : ℝ) + 1, 1]) (by simp) (by simp)
      (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
  have e4 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) =
      ![1, 2 * ((1 : ℕ) : ℝ) + 1, 2 * ((0 : ℕ) : ℝ) + 1] := by norm_num
  have row₁ := row X X' Y Y'
  rw [e4] at k₁ row₁
  obtain ⟨-, -, Fr, -, -, -, -, -, -, hr⟩ := IsFrameNormal.fill_rows
    (isTame_sphereMark glyph hglyph (X.comp Y) (X'.comp Y'))
    (isRegularPicture_sphereMark glyph hglyph (X.comp Y) (X'.comp Y')).steady
    (isTame_sphereMark glyph hglyph (X'.comp Y') (X''.comp Y''))
    (isRegularPicture_sphereMark glyph hglyph (X'.comp Y') (X''.comp Y'')).steady
    hη₀ hη one_pos ha (by simpa using ha) (by simp [cellCoord]; grind) hτ₁ hτ₂ glue hF₁ hF₂ hFv
    v (fun r _ => rfl) k₁ row₁ k₂ (row X' X'' Y' Y'')
  have hR : IsFramedNormal _ _ _ _ _ _ _ _ := ⟨Fr, hr⟩
  simp only [Nat.cast_zero, mul_zero, zero_add] at hR
  -- the places of the four spheres
  have eR : tensorPlace
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
      (fun x => tensorPlace
        (fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 1 2)
        (fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1) x + Pi.single 2 2) =
      tensorPlace
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
      (tensorPlace
        (fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 2 2 + Pi.single 1 2)
        fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1 + Pi.single 2 2) := by
    refine congrArg (tensorPlace _) ((comp_tensorPlace (fun r => r + Pi.single 2 2) _ _).trans ?_)
    exact congrArg (fun t => tensorPlace t _) (funext fun x => add_right_comm _ _ _)
  rw [eR] at hR
  have hR' := hR.tensorμ
  have eL : tensorPlace
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 2 2 + Pi.single 1 2)
      (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
        fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1 + Pi.single 2 2) =
      tensorPlace
      (fun x => tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1)
        (fun x => ((P.sphereChart X' X'').toHomeomorph x).1 + Pi.single 2 2) x + Pi.single 1 2)
      (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
        fun x => ((P.sphereChart Y' Y'').toHomeomorph x).1 + Pi.single 2 2) :=
    congrArg (fun t => tensorPlace t _) (comp_tensorPlace (fun r => r + Pi.single 1 2) _ _).symm
  rw [eL, besideMark_comm (i := 2) (j := 1) (by decide),
    besidePart_comm (i := 2) (j := 1) (by decide)] at hR'
  have d := (data X X' X'').beside (data Y Y' Y'') (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 3])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  norm_num at hL hR' d
  exact hL.unique hR' d.cell d.part d.place

end DefectTQFT

end
