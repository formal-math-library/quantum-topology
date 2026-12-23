/-
The zigzag of the bends at a dagger is an identity.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Zigzag

/-!
# The mirrored zigzag

A valley beside a strip of the dagger, stacked under this strip beside an arch, is in normal form
in the picture of a mirrored zigzag; the mirrored prism straightens it, so the composite is the
ball of the identity of the dagger.

## Main results

* `DefectTQFT.DualPresentation.zigzag_dagger_eq`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

/-- The mirrored middle coordinate of a zigzag has the properties needed to stack. -/
theorem zigzagCoord_mirror_properties {θ η : ℝ} (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4)
    {t : ℝ × ℝ → ℝ} (ht : t = fun p => 3 - zigzagCoord (4 / η) θ (1 - p.1, p.2)) :
    IsPiecewiseAffine t ∧ (∀ Z, StrictMono fun y => t (y, Z)) ∧
    (∀ Z, Function.Surjective fun y => t (y, Z)) ∧ (∀ Z, t (0, Z) = -1 ∧ t (1, Z) = 4) ∧
    (∀ Z, t (η / 4, Z) ≤ 0 ∧ 3 ≤ t (1 - η / 4, Z)) ∧
    ∀ y Z Z', (Z ≤ 0 ∧ Z' ≤ 0) ∨ (Z ∈ Icc 1 (5 / 2) ∧ Z' ∈ Icc 1 (5 / 2)) ∨
      (7 / 2 ≤ Z ∧ 7 / 2 ≤ Z') → t (y, Z) = t (y, Z') := by
  obtain ⟨pa, mono, surj, ends, near, still⟩ := zigzagCoord_properties hη hηθ hθ
  subst ht
  refine ⟨(IsPiecewiseAffine.const 3).sub (pa.comp
      (((IsPiecewiseAffine.const (1 : ℝ)).sub IsPiecewiseAffine.fst).prodMk
        IsPiecewiseAffine.snd)),
    fun Z x y h => ?_, fun Z v => ?_, fun Z => ⟨?_, ?_⟩, fun Z => ⟨?_, ?_⟩,
    fun y Z Z' h => ?_⟩
  · have := mono Z (show 1 - y < 1 - x by linarith)
    simp only at this ⊢
    linarith
  · obtain ⟨u, hu⟩ := surj Z (3 - v)
    exact ⟨1 - u, by simp [hu]⟩
  · simp [(ends Z).2]; norm_num
  · simp [(ends Z).1]; norm_num
  · linarith [(near Z).2]
  · simp only [sub_sub_cancel]
    linarith [(near Z).1]
  · simp only [still (1 - y) Z Z' h]

variable (P : DualPresentation A)

/-- A strip of a dagger beside a valley under an arch beside this strip is the ball of the identity
of the dagger. -/
theorem DualPresentation.zigzag_dagger_eq {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)
    (e : StepSequence.comp (FoldedSequence.dagger X)
        (StepSequence.comp X (FoldedSequence.dagger X)) =
      StepSequence.comp (StepSequence.comp (FoldedSequence.dagger X) X) (FoldedSequence.dagger X))
    (e₀ : StepSequence.comp .nil (FoldedSequence.dagger X) = FoldedSequence.dagger X)
    (e₁ : StepSequence.comp (FoldedSequence.dagger X) .nil = FoldedSequence.dagger X) :
    P.dualGrayBordisms.castBall e₀ e₁ (P.dualGrayBordisms.vcompBalls
      (P.dualGrayBordisms.hcompBalls (P.dualGrayBordisms.coevBall X)
        (P.dualGrayBordisms.idBall (P.dualGrayBordisms.dagger X)))
      (P.dualGrayBordisms.castBall e rfl (P.dualGrayBordisms.hcompBalls
        (P.dualGrayBordisms.idBall (P.dualGrayBordisms.dagger X)) (P.dualGrayBordisms.evBall X)))) =
      P.dualGrayBordisms.idBall (P.dualGrayBordisms.dagger X) := by
  have hg : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  set X' := FoldedSequence.dagger X
  obtain ⟨ξ, hξ, hξ₄, hX⟩ := X.exists_margin FoldedLabel.glyph
  obtain ⟨η₁, hη₁, -, hcoev⟩ := P.exists_isFrameNormal_coevBall X
  obtain ⟨η₂, hη₂, -, hev⟩ := P.exists_isFrameNormal_evBall X
  obtain ⟨ξ₁, hξ₁, -, hV⟩ := (StepSequence.comp X' X).exists_margin FoldedLabel.glyph
  obtain ⟨ξ₂, hξ₂, -, hA⟩ := (StepSequence.comp X X').exists_margin FoldedLabel.glyph
  obtain ⟨ξ₃, hξ₃, -, hW⟩ :=
    (StepSequence.comp (StepSequence.comp X' X) X').exists_margin FoldedLabel.glyph
  obtain ⟨ξ₄, hξ₄', -, hg₀⟩ := (StepSequence.nil (G := FoldedLabel) (f := g)).exists_margin
    FoldedLabel.glyph
  obtain ⟨ξ₅, hξ₅, -, hf₀⟩ := (StepSequence.nil (G := FoldedLabel) (f := f)).exists_margin
    FoldedLabel.glyph
  obtain ⟨ξ₆, hξ₆, -, hD⟩ := X'.exists_margin FoldedLabel.glyph
  obtain ⟨η, hη, hηθ, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ ξ ∧ η ≤ η₁ ∧
      η ≤ η₂ ∧ η ≤ ξ₁ ∧ η ≤ ξ₂ ∧ η ≤ ξ₃ ∧ η ≤ ξ₄ ∧ η ≤ ξ₅ ∧ η ≤ ξ₆ := by
    refine ⟨min (ξ / 3) (min η₁ (min η₂ (min ξ₁ (min ξ₂ (min ξ₃ (min ξ₄ (min ξ₅ ξ₆))))))),
      by simp only [lt_min_iff]; exact ⟨by linarith, hη₁, hη₂, hξ₁, hξ₂, hξ₃, hξ₄', hξ₅, hξ₆⟩,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  have hη₄ : η ≤ 1 / 4 := by linarith
  have hXθ := hX ξ le_rfl
  have hDη := hD η l₈
  have idc := fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hg X' hη hη₄ hDη
    (F := F) hF hFη fun _ => 0
  have hu₀ := P.toPresentation.isFramedNormal_hcompBalls hg hη hη₄ (hg₀ η l₆) (hV η l₃) hDη hDη
    (coevMark_clamp X) (productMark_boxClamp X')
    (fun F hF hFη => hcoev η hη l₁ F hF hFη fun _ => 0) idc
  have hu := P.toPresentation.isFramedNormal_castBall e₀ rfl hu₀
  have hv₀ := P.toPresentation.isFramedNormal_hcompBalls hg hη hη₄ hDη hDη (hA η l₄) (hf₀ η l₇)
    (productMark_boxClamp X') (evMark_clamp X) idc
    (fun F hF hFη => hev η hη l₂ F hF hFη fun _ => 0)
  have hv := P.toPresentation.isFramedNormal_castBall e e₁ hv₀
  have hbw := strictMono_bendWidth hξ hξ₄
  have hbs : Function.Surjective (bendWidth ξ) := fun v => mem_range_of_exists_le_of_exists_ge
    (isPiecewiseAffine_bendWidth ξ).continuous
    ⟨min v 0, ((bendWidth_cases hξ hξ₄ _).1 (min_le_right _ _)).trans_le (min_le_left _ _)⟩
    ⟨max v (2 + ξ), (le_max_left _ _).trans
      ((bendWidth_cases hξ hξ₄ _).2.2.1 (le_max_right _ _)).ge⟩
  set Γ := mirrorZigzagMark (X.drawing FoldedLabel.glyph) with hΓ
  obtain ⟨width, across, behind, front, lowLevel, highLevel⟩ :=
    zigzagMark_properties hXθ hξ hξ₄ (Γ := Γ) (.inr rfl)
  have e4 : bendWidth ξ (3 + 1) = 4 :=
    ((bendWidth_cases hξ hξ₄ _).2.2.1 (by linarith)).trans (by ring)
  have e1 : bendWidth ξ (-1) = -1 := (bendWidth_cases hξ hξ₄ _).1 (by norm_num)
  have hu' := IsFramedNormal.widen hu (H := fun y => 3 - bendWidth ξ (3 - y))
    (Γ' := fun r => Γ ![r 0, r 1, max 0 (min 1 (r 2))]) (W' := 2 * ((1 : ℕ) : ℝ) + 1)
    ((IsPiecewiseAffine.const 3).sub ((isPiecewiseAffine_bendWidth ξ).comp
      ((IsPiecewiseAffine.const 3).sub IsPiecewiseAffine.id)))
    (fun x y h => by have := hbw (show 3 - y < 3 - x by linarith); simp only; linarith)
    (fun v => by obtain ⟨u, hu⟩ := hbs (3 - v); exact ⟨3 - u, by simp [hu]⟩) (by norm_num)
    (by rw [show (3 : ℝ) - -1 = 3 + 1 by norm_num, e4]; norm_num)
    (by rw [show (3 : ℝ) - (3 + 1) = -1 by norm_num, e1]; norm_num)
    (besideMark_boxClamp (productMark_boxClamp X') (coevMark_clamp X))
    fun r => by simpa [bendRise] using (besideMark_strip_valley hXθ hξ hξ₄ r).symm
  have hv' := IsFramedNormal.widen hv
    (Γ' := fun r => Γ ![r 0, r 1, 5 / 2 + max 0 (min 1 (r 2))]) (W' := 2 * ((1 : ℕ) : ℝ) + 1)
    (isPiecewiseAffine_bendWidth ξ) hbw hbs (by norm_num)
    (by rw [e1]; norm_num) (by rw [e4]; norm_num)
    (besideMark_boxClamp (evMark_clamp X) (productMark_boxClamp X'))
    fun r => by simpa [bendRise] using (besideMark_arch_strip hXθ hξ hξ₄ r).symm
  set t : ℝ × ℝ → ℝ := fun p => 3 - zigzagCoord (4 / η) ξ (1 - p.1, p.2) with ht
  obtain ⟨pa, mono, surj, ends, near, still⟩ := zigzagCoord_mirror_properties hη hηθ hξ₄ ht
  obtain ⟨δ, hn, hb⟩ := P.toPresentation.exists_isNormal_stack hg (t := t) (η := η)
    (X₀ := X') (X₁ := X') hη hη₄ hDη (hW η l₅) hDη hu' hv' width (across η (by linarith))
    behind front lowLevel highLevel pa mono surj (fun Z => (ends Z).1) (fun Z => (ends Z).2)
    (fun Z => (near Z).1) (fun Z => le_of_eq_of_le (by norm_num) (near Z).2) still
    (fun x y Z h => (zigzagMark_read hXθ hη hηθ hξ₄ x y Z (.inl h)).2)
    (fun x y Z h => ((zigzagMark_read_middle hXθ hη hηθ hξ₄ x y Z h).2).trans (by rw [e]))
    (fun x y Z h => (zigzagMark_read hXθ hη hηθ hξ₄ x y Z (.inr (.inl h))).2)
    fun x y Z h => (zigzagMark_read hXθ hη hηθ hξ₄ x y Z (.inr (.inr h))).2
  obtain ⟨hfin, hedge⟩ := drawing_strip_lines hXθ hξ.le (by linarith)
  obtain ⟨Q, hfix, hQ⟩ := exists_keepsMarks_mirrorZigzag hη hηθ hξ₄
    (drawing_margin_plain hXθ hξ.le (by linarith)).1 hfin hedge
  rw [← productMark_dagger_eq_levelMark] at hQ
  have hμ : (fun q : Fin 3 → ℝ => Γ ![q 0, t (q 1, 5 * q 2 - 3 / 4), 5 * q 2 - 3 / 4]) =
      levelMark (X.drawing FoldedLabel.glyph)
        (fun p => squareLevel (4 / η) ξ (1 - p.1, p.2))
        {p | zigzagCoord (4 / η) ξ (1 - p.1, 5 * p.2 - 3 / 4) ∈ Icc 1 2} := funext fun q => by
    simp [hΓ, ht, mirrorZigzagMark, levelMark, squareLevel]
    grind
  rw [← hμ] at hQ
  refine (GrayBordisms.castBall_vcompBalls _ _ _ _).trans ((congrArg₂ _ rfl ?_).trans
    (P.toPresentation.eq_idBall_of_prism hg hη hη₄ hDη hn hb hfix hQ))
  exact GrayBordisms.castBall_castBall _ _ _ _ _

end DefectTQFT

end
