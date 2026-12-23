import Canon.Lemmas.DefectTQFT.Gray.Slide.MateBands
import Canon.Lemmas.DefectTQFT.Gray.Slide.Strips

/-!
# The layers of the picture of the mate

The picture of the mate consists of three rows: two U-bends beside product strips and, between
them, three strips.  At the heights where the rows meet it shows composites of the sequences, read
at squeezed column times.

## Main results

* `DefectTQFT.mateMark_rows`: the picture as three bands one above the other.
* `DefectTQFT.mateBand_coev`, `DefectTQFT.mateBand_strips`, `DefectTQFT.mateBand_ev`.
* `DefectTQFT.mateMark_levels`, `DefectTQFT.exists_bandTime`: the sequences between the rows.
-/

noncomputable section

open Function Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {η : ℝ}

section Times

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {h k : SurfaceWord A.data a b}

/-- Where a picture shows the columns of two sequences at squeezed coordinates, it shows their
composite at a squeezed column time. -/
theorem exists_bandTime {φ : ℝ → ℝ} (hφ : IsPiecewiseAffine φ) (hm : StrictMono φ)
    (hout : ∀ s, s ≤ 0 ∨ 3 ≤ s → φ s = s) (L : StepSequence G f h) (R : StepSequence G h k)
    {μ : ℝ → ℝ → Mark D.Label} (hμ : ∀ x s, μ x (φ s) = L.columns glyph R x s) :
    ∃ T : ℝ → ℝ, IsPiecewiseAffine T ∧ StrictMono T ∧ (∀ y ≤ -1 / 4, T y = y) ∧
      (∀ y, 5 / 4 ≤ y → T y = y + 2) ∧
      (∀ y, y ≤ 0 ∨ 1 ≤ y → T y = columnTime (fun y => y + max 0 (min 1 y)) y) ∧
      T 0 < 0 ∧ 3 < T 1 ∧ ∀ x y, μ x (T y) = (L.comp R).drawing glyph x y := by
  obtain ⟨V, V1, V2, V3, V4, hV, -⟩ := StepSequence.exists_columnTime glyph L R
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := isColumnTime_squeezed hφ hm hout V1 V2 V3 V4
  exact ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun x y => (hμ x _).trans (hV x y).symm⟩

end Times

variable (X Y : FoldedSequence f g)

/-- The picture does not change with the height between its bends, but at its switch. -/
theorem mateMark_congr_height (x y : ℝ) {z z' : ℝ}
    (h : max 0 (min 5 z) = max 0 (min 5 z') ∨ z ∈ Icc (1 : ℝ) 4 ∧ z' ∈ Icc (1 : ℝ) 4)
    (h' : z ≤ 5 / 2 ↔ z' ≤ 5 / 2) :
    mateMark X Y ![x, y, z] = mateMark X Y ![x, y, z'] := by
  simp only [mateMark_apply, h']
  rcases h with h | ⟨h₁, h₂⟩
  · simp only [h]
  · have e : zigzagHeight 3 (3 - y) (max 0 (min 5 z)) =
        zigzagHeight 3 (3 - y) (max 0 (min 5 z')) := by
      rw [min_eq_right (by linarith [h₁.2] : z ≤ 5), max_eq_right (by linarith [h₁.1] : 0 ≤ z),
        min_eq_right (by linarith [h₂.2] : z' ≤ 5), max_eq_right (by linarith [h₂.1] : 0 ≤ z'),
        zigzagHeight_middle _ h₁, zigzagHeight_middle _ h₂]
    simp only [e]

/-- The picture is made of three bands one above the other. -/
theorem mateMark_rows :
    besideMark 2 1 (besideMark 2 0 (mateBand X Y 0) (mateBand X Y 2)) (mateBand X Y 4) =
      mateMark X Y := by
  funext r
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, r = ![x, y, z] :=
    ⟨r 0, r 1, r 2, by funext i; fin_cases i <;> rfl⟩
  simp only [besideMark, mateBand, Pi.sub_apply, Pi.single_eq_same, Matrix.cons_val]
  norm_num [Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
  split_ifs with h h'
  · refine mateMark_congr_height X Y x y ?_ (by grind)
    rcases le_or_gt 4 z with k | k
    · exact .inl (by grind)
    · exact .inr ⟨⟨by grind, by grind⟩, by linarith, k.le⟩
  · refine mateMark_congr_height X Y x y ?_ (by grind)
    exact .inr ⟨⟨by grind, by grind⟩, by linarith, by linarith⟩
  · refine mateMark_congr_height X Y x y ?_ (by grind)
    rcases le_or_gt z 1 with k | k
    · exact .inl (by grind)
    · exact .inr ⟨⟨by grind, by grind⟩, k.le, by linarith⟩

section Margins

variable (hη₀ : 0 < η) (hη : η ≤ 1 / 8)
  (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
  (hY : StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y)
include hη₀ hη hX hY

/-- The bottom band shows the valley of `X` beside the product strip of the dagger of `Y`. -/
theorem mateBand_coev (x s z : ℝ) :
    mateBand X Y 0 ![x, bendSqueeze η s, innerCoord z] =
      besideMark 1 0 (productMark FoldedLabel.glyph (FoldedSequence.dagger Y)) (coevMark X)
        ![x, s, z] := by
  simp only [mateBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add]
  rw [mateMark_bottom X Y hη₀ hη hX hY x s ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩]
  simp [besideMark, coevMark, valleyMark, innerClamp, productMark]

/-- The middle band shows three strips, the middle one switched at half height. -/
theorem mateBand_strips (x s z : ℝ) :
    mateBand X Y 2 ![x, gapSqueeze η 2 (gapSqueeze η 1 s), z] =
      stripsMark FoldedLabel.glyph (FoldedSequence.dagger X) X Y (FoldedSequence.dagger Y)
        ![x, s, z] := by
  simp only [mateBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mateMark_middle X Y hη₀ hη hX hY x s (by constructor <;> grind)]
  have hz : 2 + max 0 (min 1 z) ≤ 5 / 2 ↔ z ≤ 1 / 2 := by grind
  simp only [stripsMark, besideMark, heightSwitch, diagramCell, Pi.sub_apply, Pi.single_eq_same,
    Matrix.cons_val, hz]
  norm_num [Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  split_ifs <;> first | rfl | (exfalso; linarith) | (congr 1; ring)

/-- The top band shows the product strip of the dagger of `X` beside the arch of `Y`. -/
theorem mateBand_ev (x s z : ℝ) :
    mateBand X Y 4 ![x, bendSqueezeTop η s, innerCoord z] =
      besideMark 1 0 (evMark Y) (productMark FoldedLabel.glyph (FoldedSequence.dagger X))
        ![x, s, z] := by
  simp only [mateBand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mateMark_top X Y hη₀ hη hX hY x s ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩]
  simp [besideMark, evMark, archMark, innerClamp, productMark]

/-- At the four heights between its rows the picture shows the columns of the sequences there. -/
theorem mateMark_levels (x s : ℝ) :
    mateMark X Y ![x, bendSqueeze η s, 0] =
        (StepSequence.nil : FoldedSequence g g).columns FoldedLabel.glyph
          (FoldedSequence.dagger Y) x s ∧
      mateMark X Y ![x, bendSqueeze η s, 1] =
        (StepSequence.comp (FoldedSequence.dagger X) X).columns FoldedLabel.glyph
          (FoldedSequence.dagger Y) x s ∧
      mateMark X Y ![x, bendSqueezeTop η s, 4] =
        StepSequence.columns FoldedLabel.glyph (FoldedSequence.dagger X)
          (StepSequence.comp Y (FoldedSequence.dagger Y)) x s ∧
      mateMark X Y ![x, bendSqueezeTop η s, 5] =
        StepSequence.columns FoldedLabel.glyph (FoldedSequence.dagger X)
          (StepSequence.nil : FoldedSequence f f) x s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mateMark_bottom X Y hη₀ hη hX hY x s ⟨le_rfl, zero_le_one⟩]
    unfold StepSequence.columns
    have e := X.drawing_of_nonpos FoldedLabel.glyph
      (by linarith [abs_nonneg (2 * (s - 2) - 1)] : 0 - |2 * (s - 2) - 1| ≤ 0) x
    split_ifs
    exacts [e, (congrArg Mark.reverseLine e).trans (SurfaceWord.reverseLine_drawing_eq _ _), rfl]
  · rw [mateMark_bottom X Y hη₀ hη hX hY x s ⟨zero_le_one, le_rfl⟩]
    unfold StepSequence.columns
    have e := drawing_dagger_comp X x (s - 2)
    split_ifs at e ⊢ with h₁ h₂ h₃ <;> try rfl
    · refine Eq.trans ?_ e.symm
      congr 1; rw [abs_of_nonpos (by linarith)]; linarith
    · obtain rfl : s = 5 / 2 := by linarith
      refine Eq.trans ?_ e.symm
      norm_num
      rw [X.drawing_of_one_le _ le_rfl]
      exact (SurfaceWord.reverseLine_drawing_eq _ _).symm
    · linarith
    · refine Eq.trans ?_ e.symm
      congr 2; rw [abs_of_nonneg (by linarith)]; linarith
  · have e := mateMark_top X Y hη₀ hη hX hY x s (w := 0) ⟨le_rfl, zero_le_one⟩
    rw [add_zero] at e
    rw [e]
    unfold StepSequence.columns
    have e' := drawing_comp_dagger Y x s
    split_ifs at e' ⊢ with h₁ h₂ <;> try rfl
    all_goals refine Eq.trans ?_ e'.symm
    · congr 1; rw [add_zero, abs_of_nonneg (by linarith)]
    · congr 2; rw [add_zero, abs_of_nonpos (by linarith)]; ring
  · have e := mateMark_top X Y hη₀ hη hX hY x s (w := 1) ⟨zero_le_one, le_rfl⟩
    norm_num at e
    rw [e]
    unfold StepSequence.columns
    have e' := Y.drawing_of_one_le FoldedLabel.glyph
      (by linarith [abs_nonneg (2 * s - 1)] : 1 ≤ |2 * s - 1| + 1) x
    split_ifs
    exacts [rfl, e', (congrArg Mark.reverseLine e').trans (SurfaceWord.reverseLine_drawing_eq _ _)]

end Margins

end DefectTQFT

end
