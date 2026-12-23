/-
The balls of the two bends in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Marks
import Canon.Lemmas.DefectTQFT.Gray.Frame.CellCoord
import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal

/-!
# The bends in normal form

A closed ball with a picture that does not see the margins of the cube and shows its sphere on the
boundary is in normal form in this picture along any frame that moves points inside the margins
only. The two bends of a presentation with duals are such balls.

## Main results

* `DefectTQFT.DefectBordism.IsBall.isFrameNormal`.
* `DefectTQFT.DualPresentation.exists_isFrameNormal_coevBall`,
  `DefectTQFT.DualPresentation.exists_isFrameNormal_evBall`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- A ball with a picture that does not see the margins is in normal form along every frame that
moves inside the margins only. -/
theorem DefectBordism.IsBall.isFrameNormal (hglyph : glyph.IsLineOrTurn)
    {X Y : StepSequence G f g} {M : DefectObj D} {V : DefectBordism (DefectObj.empty D) M}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {μ : (Fin 3 → ℝ) → Mark D.Label} (hV : V.IsBall μ ![1, 1, 1] ψ)
    (hbent : IsBentPicture μ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (hbd : EqOn μ (sphereMark glyph X Y) cubeBoundary) {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4)
    (hμ : ∀ r, μ (fun i => marginClamp η (r i)) = μ r) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hF : IsCellFrame F 0 1) (hFη : ∀ q i, marginClamp η (F q i) = marginClamp η (q i))
    (π : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsFrameNormal V.toHom (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X Y) F 0 1
      μ univ π := by
  have hμF : (fun q => μ (F q)) = μ := funext fun q => by
    rw [← hμ, funext (hFη q), hμ]
  refine ⟨hF, ⟨η / 2, ?_⟩, fun q hq => by rw [hμF]; exact hbd hq⟩
  rw [hμF]
  have hone : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
  have hbox : boxWithHoles (![1, 1, 1] : Fin 3 → ℝ) [] = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    simp [boxWithHoles, hone]
  obtain ⟨e, e', he, hstr, hpic⟩ := hV.exists_isPictured (fun i => by simp [hone])
    (hbox ▸ hbent.isTame) fun x => F.symm (π x)
  simp only [hone, Pi.one_apply, one_mul] at hpic hstr
  rw [← hone, hbox] at hpic
  rw [show {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ univ} =
    {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} by simp]
  refine V.isNormal_of_push hpic (T := Homeomorph.refl _) (KeepsMarks.refl fun _ _ => rfl)
    (image_id _) he (fun x => rfl) (half_pos hη₀) (by linarith) (fun q hq => hq)
    (fun q hq _ => hq) hbent
    (isSphereDiagram_of_eqOn glyph hglyph (fun q _ => ?_) hbd) (fun p hp => ?_)
    (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2) fun x => ?_
  · rw [← hμ, ← hμ (flatPoint (η / 2) q)]
    refine congrArg μ (funext fun i => ?_)
    simp only [flatPoint, marginClamp]
    grind
  · have hp' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    exact (hstr p hp').trans (congrArg Mark.stratum (hbd hp')).symm
  · have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this

variable (X : FoldedSequence f g) {η : ℝ}

/-- A valley does not see the margins of the cube. -/
theorem coevMark_marginClamp (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
    (h0 : 0 ≤ η) (h : η ≤ 1 / 8) (r : Fin 3 → ℝ) :
    coevMark X (fun i => marginClamp η (r i)) = coevMark X r := by
  have hiff : marginClamp η (r 1) ≤ 1 / 2 ↔ r 1 ≤ 1 / 2 := by
    simp only [marginClamp]; grind
  simp only [coevMark, valleyMark, innerClamp, innerCoord, hiff]
  rw [show max 0 (min 1 (2 * marginClamp η (r 2) - 1 / 2)) = max 0 (min 1 (2 * r 2 - 1 / 2)) by
      simp only [marginClamp]; grind]
  rw [hX (marginClamp η (r 0)), hX (r 0),
    show marginClamp (2 * η) (marginClamp η (r 0)) = marginClamp (2 * η) (r 0) by
      simp only [marginClamp]; grind,
    show marginClamp (2 * η)
        (max 0 (min 1 (2 * r 2 - 1 / 2)) - |2 * marginClamp η (r 1) - 1|) =
      marginClamp (2 * η) (max 0 (min 1 (2 * r 2 - 1 / 2)) - |2 * r 1 - 1|) by
      simp only [marginClamp]; grind]

/-- An arch does not see the margins of the cube. -/
theorem evMark_marginClamp (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
    (h0 : 0 ≤ η) (h : η ≤ 1 / 8) (r : Fin 3 → ℝ) :
    evMark X (fun i => marginClamp η (r i)) = evMark X r := by
  have hiff : 1 / 2 ≤ marginClamp η (r 1) ↔ 1 / 2 ≤ r 1 := by
    simp only [marginClamp]; grind
  simp only [evMark, archMark, innerClamp, innerCoord, hiff]
  rw [show max 0 (min 1 (2 * marginClamp η (r 2) - 1 / 2)) = max 0 (min 1 (2 * r 2 - 1 / 2)) by
      simp only [marginClamp]; grind]
  rw [hX (marginClamp η (r 0)), hX (r 0),
    show marginClamp (2 * η) (marginClamp η (r 0)) = marginClamp (2 * η) (r 0) by
      simp only [marginClamp]; grind,
    show marginClamp (2 * η)
        (|2 * marginClamp η (r 1) - 1| + max 0 (min 1 (2 * r 2 - 1 / 2))) =
      marginClamp (2 * η) (|2 * r 1 - 1| + max 0 (min 1 (2 * r 2 - 1 / 2))) by
      simp only [marginClamp]; grind]

/-- For small margins the ball of a coevaluation is in normal form in its valley along every
frame that moves inside the margins only. -/
theorem DualPresentation.exists_isFrameNormal_coevBall (P : DualPresentation A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 8 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
        (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        ∀ π, IsFrameNormal (P.coevBall X).toHom
          (fun x => ((P.sphereChart .nil _).toHomeomorph x).1)
          (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
          F 0 1 (coevMark X) univ π := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  refine ⟨min (1 / 8) (ξ / 2), lt_min (by norm_num) (half_pos hξ), min_le_left _ _,
    fun η h0 hle F hF hFη π => ?_⟩
  exact (P.coevBall_isBall X).isFrameNormal FoldedLabel.isLineOrTurn_glyph
    (isBentPicture_coevMark X) (eqOn_coevMark X) h0 (by linarith [hle.trans (min_le_left _ _)])
    (coevMark_marginClamp X (hX _ (by linarith [hle.trans (min_le_right _ _)])) h0.le
      (hle.trans (min_le_left _ _))) hF hFη π

/-- For small margins the ball of an evaluation is in normal form in its arch along every frame
that moves inside the margins only. -/
theorem DualPresentation.exists_isFrameNormal_evBall (P : DualPresentation A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 8 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
        (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        ∀ π, IsFrameNormal (P.evBall X).toHom
          (fun x => ((P.sphereChart _ .nil).toHomeomorph x).1)
          (sphereMark FoldedLabel.glyph (StepSequence.comp X (FoldedSequence.dagger X)) .nil)
          F 0 1 (evMark X) univ π := by
  obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin FoldedLabel.glyph
  refine ⟨min (1 / 8) (ξ / 2), lt_min (by norm_num) (half_pos hξ), min_le_left _ _,
    fun η h0 hle F hF hFη π => ?_⟩
  exact (P.evBall_isBall X).isFrameNormal FoldedLabel.isLineOrTurn_glyph
    (isBentPicture_evMark X) (eqOn_evMark X) h0 (by linarith [hle.trans (min_le_left _ _)])
    (evMark_marginClamp X (hX _ (by linarith [hle.trans (min_le_right _ _)])) h0.le
      (hle.trans (min_le_left _ _))) hF hFη π

end DefectTQFT

end
