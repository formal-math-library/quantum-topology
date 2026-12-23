import Canon.Lemmas.DefectTQFT.Gray.Frame.Cast
import Canon.Lemmas.DefectTQFT.Gray.Frame.Rows
import Canon.Lemmas.DefectTQFT.Gray.Presented
import Canon.Lemmas.DefectTQFT.Gray.Slide.Mate
import Canon.Lemmas.DefectTQFT.Gray.Slide.MateLayers
import Canon.Lemmas.DefectTQFT.Gray.Slide.Straighten

/-!
# The mate in framed normal form

The mate is a ball of vertical composition over another one: a valley beside a product strip, three
strips with the sphere as a hole in the middle one, an arch beside a product strip.  So it is in
framed normal form in the zigzag picture, off the place of the sphere.

## Main results

* `DefectTQFT.DualGrayBordisms.mate_eq`.
* `DefectTQFT.DualPresentation.exists_isFramedNormal_mate`.
* `DefectTQFT.DualPresentation.isTurnedShell_mate`: the mate is the shell of the turned sphere.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe w uc v u u₀

namespace DualGrayBordisms

open GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  (B : DualGrayBordisms.{w, uc, v, u, u₀} C) {a b : B.Obj} {f g : B.Hom₁ a b}

/-- The mate is three layers stacked: a ball, two strips around the sphere and a ball. -/
theorem mate_eq (hB : B.toGrayBordisms.IsCoherent) (X Y : B.Hom₂ f g) :
    B.mate hB X Y = (ρ_ _).inv ≫ (((λ_ _).inv ≫
      (B.castBall (hB.id_comp₂ _) rfl (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger Y))) ⊗ₘ
        ((ρ_ (B.sphere X Y)).inv ≫ (((λ_ (B.sphere X Y)).inv ≫
          (B.idBall (B.dagger X) ⊗ₘ 𝟙 (B.sphere X Y)) ≫ B.hcomp) ⊗ₘ B.idBall (B.dagger Y)) ≫
            B.hcomp)) ≫ B.vcomp) ⊗ₘ
      B.castBall (hB.comp₂_assoc _ _ _).symm (hB.comp₂_id _)
        (B.hcompBalls (B.idBall (B.dagger X)) (B.evBall Y))) ≫ B.vcomp := by
  have hr : ∀ {M N J K : C} (k : M ⟶ N) (j : 𝟙_ C ⟶ J) (h : N ⊗ J ⟶ K),
      k ≫ (ρ_ N).inv ≫ N ◁ j ≫ h = (ρ_ M).inv ≫ (k ⊗ₘ j) ≫ h := fun k j h => by
    rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]
  have hl : ∀ {M N J K : C} (k : M ⟶ N) (j : 𝟙_ C ⟶ J) (h : J ⊗ N ⟶ K),
      k ≫ (λ_ N).inv ≫ j ▷ N ≫ h = (λ_ M).inv ≫ (j ⊗ₘ k) ≫ h := fun k j h => by
    rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]
  rw [mate, ← Category.assoc, ← Category.assoc, after, hr, before, hl, hcompStripRight, hr,
    hcompStripLeft, tensorHom_id]

end DualGrayBordisms

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {η : ℝ}

/-- The legs of the middle row lie in the box of the mate. -/
theorem gapSqueeze_legs (hη₀ : 0 < η) (hη : η ≤ 1 / 4) :
    IsPiecewiseAffine (fun s => gapSqueeze η 2 (gapSqueeze η 1 s)) ∧
      StrictMono (fun s => gapSqueeze η 2 (gapSqueeze η 1 s)) ∧
      Surjective (fun s => gapSqueeze η 2 (gapSqueeze η 1 s)) ∧
      gapSqueeze η 2 (gapSqueeze η 1 (-1)) < 0 ∧ 3 < gapSqueeze η 2 (gapSqueeze η 1 6) ∧
      ∀ s ∈ Icc (0 : ℝ) 5, gapSqueeze η 2 (gapSqueeze η 1 s) ∈ Icc (0 : ℝ) 3 := by
  obtain ⟨p₁, m₁, s₁⟩ := gapSqueeze_homeo hη₀ 1
  obtain ⟨p₂, m₂, s₂⟩ := gapSqueeze_homeo hη₀ 2
  have low : ∀ s ≤ (0 : ℝ), gapSqueeze η 2 (gapSqueeze η 1 s) = s := fun s hs => by
    rw [(gapSqueeze_spec hη₀ hη 1 s).1 (by linarith),
      (gapSqueeze_spec hη₀ hη 2 s).1 (by linarith)]
  have high : ∀ s, 5 ≤ s → gapSqueeze η 2 (gapSqueeze η 1 s) = s - 2 := fun s hs => by
    rw [(gapSqueeze_spec hη₀ hη 1 s).2.1 (by linarith),
      (gapSqueeze_spec hη₀ hη 2 _).2.1 (by linarith)]
    ring
  refine ⟨p₂.comp p₁, m₂.comp m₁, s₂.comp s₁, ?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · rw [low _ (by norm_num)]; norm_num
  · rw [high _ (by norm_num)]; norm_num
  · exact (low 0 le_rfl).ge.trans (m₂.monotone (m₁.monotone hs.1))
  · exact (m₂.monotone (m₁.monotone hs.2)).trans ((high 5 le_rfl).le.trans (by norm_num))

/-- The middle band is cell data around the place of the sphere. -/
theorem isCellData_slotBand {X Y : FoldedSequence f g} {Z : Type*} {π : Z → Fin 3 → ℝ}
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hS : ∀ q, S q = ![q 0, slotCoord η (q 1), 2 + q 2]) (hπ : ∀ z, π z ∈ cubeBoundary) :
    IsCellData ![1, 3, 1] (mateBand X Y 2) {r | r + Pi.single 2 2 ∈ S '' offCube}
      fun z => ![π z 0, gapSqueeze η 2 (gapSqueeze η 1 (π z 1 + 2)), π z 2] := by
  obtain ⟨-, -, -, -, -, gI⟩ := gapSqueeze_legs hη₀ hη
  refine ⟨mateBand_clamp ⟨by norm_num, by norm_num⟩, fun r hr => ?_, fun x => ⟨fun i => ?_,
    fun i => ?_⟩⟩
  · obtain ⟨q, hq⟩ := S.surjective (r + Pi.single 2 2)
    have hI := notMem_offCube.1 fun h => hr ⟨q, h, hq⟩
    have e : r = S q - Pi.single 2 2 := by rw [hq, add_sub_cancel_right]
    have := gI (2 + q 1) ⟨by linarith [(hI 1).1], by linarith [(hI 1).2]⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      fin_cases i <;>
        simp [e, hS, slotCoord, Matrix.vecHead, Matrix.vecTail] at this ⊢ <;>
        linarith [(hI 0).1, (hI 0).2, (hI 2).1, (hI 2).2, this.1, this.2]
  all_goals
    have hin := (hπ x).1
    have := gI (π x 1 + 2) ⟨by linarith [(hin 1).1], by linarith [(hin 1).2]⟩
    fin_cases i <;> simp <;>
      linarith [(hin 0).1, (hin 0).2, (hin 2).1, (hin 2).2, this.1, this.2]

/-- Two pictures of closed balls beside each other are cell data. -/
theorem isCellData_balls {Γ₀ Γ₁ : (Fin 3 → ℝ) → Mark D.Label}
    (c₀ : ∀ r, Γ₀ (boxClamp 0 1 r) = Γ₀ r) (c₁ : ∀ r, Γ₁ (boxClamp 0 1 r) = Γ₁ r) :
    IsCellData ![1, 3, 1] (besideMark 1 0 Γ₀ Γ₁) univ
      fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ) := by
  have data : ∀ Γ : (Fin 3 → ℝ) → Mark D.Label, (∀ r, Γ (boxClamp 0 1 r) = Γ r) →
      IsCellData (1 : Fin 3 → ℝ) Γ univ
        fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ) := fun Γ c =>
    ⟨c, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩
  exact ⟨((data _ c₁).beside (data _ c₀) (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1]) (by simp)
      (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      fun j hj => by fin_cases j <;> simp at hj ⊢).cell,
    fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩

namespace DualPresentation

variable (P : DualPresentation A)

/-- A coevaluation beside a product strip is in framed normal form in a valley beside a product. -/
theorem isFramedNormal_coevStrip (X : FoldedSequence f g) {h : SurfaceWord A.data a b}
    (Z : FoldedSequence g h) :
    IsFramedNormal
      (((λ_ (𝟙_ (DefectObj D))).inv ≫ ((P.coevBall X).toHom ⊗ₘ (P.idBall Z).toHom) ≫
          (P.hcomp .nil (StepSequence.comp (FoldedSequence.dagger X) X) Z Z).toHom) ≫
        eqToHom (congrArg (P.sphere ·
          (StepSequence.comp (StepSequence.comp (FoldedSequence.dagger X) X) Z))
            (StepSequence.nil_comp Z)))
      (fun x => ((P.sphereChart Z (StepSequence.comp (StepSequence.comp
        (FoldedSequence.dagger X) X) Z)).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph Z
        (StepSequence.comp (StepSequence.comp (FoldedSequence.dagger X) X) Z))
      0 ![1, 3, 1] (besideMark 1 0 (productMark FoldedLabel.glyph Z) (coevMark X)) univ
      fun _ => 0 := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η₁, h₁₀, -, m₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [(.nil : FoldedSequence g g), StepSequence.comp (FoldedSequence.dagger X) X]
  obtain ⟨η₂, h₂₀, h₂, m₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Z]
  obtain ⟨η₀, h₀, -, hcoev⟩ := P.exists_isFrameNormal_coevBall X
  obtain ⟨η, hη₀, hle⟩ : ∃ η, 0 < η ∧ η ≤ min η₁ (min η₂ η₀) :=
    ⟨_, lt_min h₁₀ (lt_min h₂₀ h₀), le_rfl⟩
  simp only [le_min_iff] at hle
  obtain ⟨l₁, l₂, l₀⟩ := hle
  have hZ := m₂ η l₂ Z (by simp)
  obtain ⟨F, hF⟩ := P.toPresentation.isFramedNormal_hcompBalls hglyph hη₀ (l₂.trans h₂)
    (m₁ η l₁ (.nil : FoldedSequence g g) (by simp))
    (m₁ η l₁ (StepSequence.comp (FoldedSequence.dagger X) X) (by simp)) hZ hZ
    (coevMark_clamp X) (fun r => Z.drawing_clamp FoldedLabel.glyph (r 0) (r 1))
    (fun F hF hFη => hcoev η hη₀ l₀ F hF hFη _)
    fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hglyph Z hη₀ (l₂.trans h₂) hZ
      hF hFη _
  exact ⟨F, hF.comp_eqToHom P.toPresentation rfl rfl (heq_of_eq (StepSequence.nil_comp Z))
    HEq.rfl _⟩

/-- An evaluation beside a product strip is in framed normal form in a product beside an arch. -/
theorem isFramedNormal_evStrip (Y : FoldedSequence f g) {h : SurfaceWord A.data a b}
    (Z : FoldedSequence h f) :
    IsFramedNormal
      (((λ_ (𝟙_ (DefectObj D))).inv ≫ ((P.idBall Z).toHom ⊗ₘ (P.evBall Y).toHom) ≫
          (P.hcomp Z Z (StepSequence.comp Y (FoldedSequence.dagger Y)) .nil).toHom) ≫
        eqToHom (congrArg (P.sphere · Z)
          (StepSequence.comp_assoc Z Y (FoldedSequence.dagger Y)).symm))
      (fun x => ((P.sphereChart (StepSequence.comp (StepSequence.comp Z Y)
        (FoldedSequence.dagger Y)) Z).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph
        (StepSequence.comp (StepSequence.comp Z Y) (FoldedSequence.dagger Y)) Z)
      0 ![1, 3, 1] (besideMark 1 0 (evMark Y) (productMark FoldedLabel.glyph Z)) univ
      fun _ => 0 := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η₁, h₁₀, -, m₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [StepSequence.comp Y (FoldedSequence.dagger Y), (.nil : FoldedSequence f f)]
  obtain ⟨η₂, h₂₀, h₂, m₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Z]
  obtain ⟨η₀, h₀, -, hev⟩ := P.exists_isFrameNormal_evBall Y
  obtain ⟨η, hη₀, hle⟩ : ∃ η, 0 < η ∧ η ≤ min η₁ (min η₂ η₀) :=
    ⟨_, lt_min h₁₀ (lt_min h₂₀ h₀), le_rfl⟩
  simp only [le_min_iff] at hle
  obtain ⟨l₁, l₂, l₀⟩ := hle
  have hZ := m₂ η l₂ Z (by simp)
  obtain ⟨F, hF⟩ := P.toPresentation.isFramedNormal_hcompBalls hglyph hη₀ (l₂.trans h₂) hZ hZ
    (m₁ η l₁ (StepSequence.comp Y (FoldedSequence.dagger Y)) (by simp))
    (m₁ η l₁ (.nil : FoldedSequence f f) (by simp))
    (fun r => Z.drawing_clamp FoldedLabel.glyph (r 0) (r 1)) (evMark_clamp Y)
    (fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hglyph Z hη₀ (l₂.trans h₂) hZ
      hF hFη _)
    fun F hF hFη => hev η hη₀ l₀ F hF hFη _
  exact ⟨F, hF.comp_eqToHom P.toPresentation rfl rfl
    (heq_of_eq (StepSequence.comp_assoc Z Y (FoldedSequence.dagger Y)).symm) HEq.rfl _⟩


/-- The mate is in framed normal form in the zigzag picture off the place of the sphere. -/
theorem exists_isFramedNormal_mate (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent)
    (X Y : FoldedSequence f g) :
    ∃ (η : ℝ) (S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)), 0 < η ∧ η ≤ 1 / 8 ∧
      StepSequence.HasMargin FoldedLabel.glyph (2 * η) X ∧
      StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y ∧
      (∀ q, S q = ![q 0, slotCoord η (q 1), 2 + q 2]) ∧
      IsFramedNormal (P.dualGrayBordisms.mate hB X Y)
        (fun x => ((P.sphereChart (FoldedSequence.dagger Y)
          (FoldedSequence.dagger X)).toHomeomorph x).1)
        (sphereMark FoldedLabel.glyph (FoldedSequence.dagger Y) (FoldedSequence.dagger X))
        0 ![1, 3, 5] (mateMark X Y) (S '' offCube)
        fun x => S ((P.sphereChart X Y).toHomeomorph x).1 := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  set Xd := FoldedSequence.dagger X with hXd
  set Yd := FoldedSequence.dagger Y with hYd
  set Z₁ : FoldedSequence g f := StepSequence.comp (StepSequence.comp Xd X) Yd with hZ₁
  set Z₂ : FoldedSequence g f := StepSequence.comp (StepSequence.comp Xd Y) Yd with hZ₂
  -- one margin for all
  obtain ⟨η₁, h₁₀, -, m₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, Y]
  obtain ⟨η₂, h₂₀, -, m₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Xd, Yd, Z₁, Z₂]
  obtain ⟨η₃, h₃₀, -, m₃⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [StepSequence.comp Xd X, StepSequence.comp Xd Y]
  obtain ⟨η, hη₀, hle⟩ : ∃ η, 0 < η ∧ η ≤ min (η₁ / 2) (min η₂ (min η₃ (1 / 8))) :=
    ⟨_, lt_min (half_pos h₁₀) (lt_min h₂₀ (lt_min h₃₀ (by norm_num))), le_rfl⟩
  simp only [le_min_iff] at hle
  obtain ⟨l₁, l₂, l₃, hη⟩ := hle
  have hη4 : η ≤ 1 / 4 := by linarith
  obtain ⟨hX2, hY2⟩ : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X ∧
      StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y :=
    ⟨m₁ _ (by linarith) X (by simp), m₁ _ (by linarith) Y (by simp)⟩
  obtain ⟨hX, hY⟩ : StepSequence.HasMargin FoldedLabel.glyph η X ∧
      StepSequence.HasMargin FoldedLabel.glyph η Y :=
    ⟨m₁ _ (by linarith) X (by simp), m₁ _ (by linarith) Y (by simp)⟩
  have hXd' := m₂ η l₂ Xd (by simp)
  have hYd' := m₂ η l₂ Yd (by simp)
  have hZ₁' := m₂ η l₂ Z₁ (by simp)
  have hZ₂' := m₂ η l₂ Z₂ (by simp)
  obtain ⟨S, -, hS⟩ := exists_mateSlot hη₀
  refine ⟨η, S, hη₀, hη, hX2, hY2, hS, ?_⟩
  have ha := isLineCoord_cellCoord hη₀ hη4
  have hcc : IsLineCoord 1 fun x => cellCoord η (cellCoord η x) :=
    ⟨ha.pa.comp ha.pa, ha.mono.comp ha.mono, ha.surj.comp ha.surj,
      (ha.mono ha.zero_lt).trans ha.zero_lt, ha.lt_one.trans (ha.mono ha.lt_one)⟩
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  -- the times between the rows
  obtain ⟨bp, bm, bs⟩ := bendSqueeze_homeo hη₀
  obtain ⟨tp, tm, ts⟩ := bendSqueezeTop_homeo hη₀
  have bout := fun s hs => (bendSqueeze_outside hη₀ hη4 (s := s) hs).1
  have tout := fun s hs => (bendSqueeze_outside hη₀ hη4 (s := s) hs).2
  obtain ⟨T₀, A1, A2, A3, A4, A5, A6, A7, A8⟩ := exists_bandTime FoldedLabel.glyph bp bm bout
    (.nil : FoldedSequence g g) Yd (μ := fun x t => mateMark X Y ![x, t, 0])
    fun x s => (mateMark_levels X Y hη₀ hη hX2 hY2 x s).1
  obtain ⟨T₁, B1, B2, B3, B4, B5, B6, B7, B8⟩ := exists_bandTime FoldedLabel.glyph bp bm bout
    (StepSequence.comp Xd X) Yd (μ := fun x t => mateMark X Y ![x, t, 1])
    fun x s => (mateMark_levels X Y hη₀ hη hX2 hY2 x s).2.1
  obtain ⟨T₂, C1, C2, C3, C4, C5, C6, C7, C8⟩ := exists_bandTime FoldedLabel.glyph tp tm tout
    Xd (StepSequence.comp Y Yd) (μ := fun x t => mateMark X Y ![x, t, 4])
    fun x s => (mateMark_levels X Y hη₀ hη hX2 hY2 x s).2.2.1
  obtain ⟨T₃, D1, D2, D3, D4, D5, D6, D7, D8⟩ := exists_bandTime FoldedLabel.glyph tp tm tout
    Xd (.nil : FoldedSequence f f) (μ := fun x t => mateMark X Y ![x, t, 5])
    fun x s => (mateMark_levels X Y hη₀ hη hX2 hY2 x s).2.2.2
  rw [StepSequence.nil_comp] at A8
  rw [← StepSequence.comp_assoc] at C8
  -- the ball below
  obtain ⟨τc, Fc, hτc, -, τc₁, hFc, hc⟩ := P.exists_isFrameNormal_band (X := X) (Y := Y) (k := 0)
    (φ := bendSqueeze η) (ζ := innerCoord) (R' := univ) (π' := p) (P.isFramedNormal_coevStrip X Yd)
    (isCellData_balls (fun r => Yd.drawing_clamp FoldedLabel.glyph (r 0) (r 1)) (coevMark_clamp X))
    bp bm bs (by rw [bout (-1) (.inl (by norm_num))]; norm_num)
    (by rw [bout (3 + 1) (.inr (by norm_num))]; norm_num)
    ((IsPiecewiseAffine.id.const_mul 2).sub (IsPiecewiseAffine.const _))
    (fun s t h => by simp only [innerCoord]; linarith)
    (fun t => ⟨(t + 1 / 2) / 2, by simp only [innerCoord]; ring⟩)
    (by simp only [innerCoord]; norm_num) (by simp only [innerCoord]; norm_num)
    ⟨le_rfl, by norm_num⟩
    (fun r => by
      rw [mateBand_coev X Y hη₀ hη hX2 hY2]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl))
    (fun r => by simp) (fun x => isEmpty_empty.elim x)
    ⟨mateBand_clamp ⟨le_rfl, by norm_num⟩, fun r hr => absurd (mem_univ r) hr,
      fun x => isEmpty_empty.elim x⟩
    hη₀ hη4 hX hY ha (cellCoord_nonpos hη4 le_rfl) (one_le_cellCoord hη4 le_rfl)
    (marginClamp_cellCoord hη₀.le hη4) A1 A2 A3 A4 A6 A7 B1 B2
    (fun y hy => (B5 y hy).trans (A5 y hy).symm) A8 (fun x y => by rw [zero_add]; exact B8 x y)
  -- the strips
  obtain ⟨hm, dm⟩ := P.isFramedNormal_strips hη₀ hη4 hXd' hX hY hYd'
    (m₃ η l₃ (StepSequence.comp Xd X) (by simp)) (m₃ η l₃ (StepSequence.comp Xd Y) (by simp))
  obtain ⟨gp, gm, gs, g₀, g₁, -⟩ := gapSqueeze_legs hη₀ hη4
  set seat := fun x => ((P.sphereChart X Y).toHomeomorph x).1 with hseat
  set R₂ : Set (Fin 3 → ℝ) := {r | r + Pi.single 2 2 ∈ S '' offCube} with hR₂
  set π₂ := fun x => ![seat x 0, gapSqueeze η 2 (gapSqueeze η 1 (seat x 1 + 2)), seat x 2] with hπ₂
  have dR : IsCellData ![1, 3, 1] (mateBand X Y 2) R₂ π₂ :=
    isCellData_slotBand hη₀ hη4 hS fun x => ((P.sphereChart X Y).toHomeomorph x).2
  obtain ⟨τm, Fm, hτm, τm₀, τm₁, hFm, hmid⟩ := P.exists_isFrameNormal_band (X := X) (Y := Y)
    (k := 2) (φ := fun s => gapSqueeze η 2 (gapSqueeze η 1 s)) (ζ := id) (R' := R₂) (π' := π₂)
    hm dm gp gm gs g₀ (by norm_num; exact g₁) IsPiecewiseAffine.id strictMono_id surjective_id
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun r => by
      refine (mateBand_strips X Y hη₀ hη hX2 hY2 (r 0) (r 1) (r 2)).trans ?_
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl))
    (fun r => by
      show ![r 0, gapSqueeze η 2 (gapSqueeze η 1 (r 1)), r 2] + Pi.single 2 2 ∈ S '' offCube ↔ _
      rw [show ![r 0, gapSqueeze η 2 (gapSqueeze η 1 (r 1)), r 2] + Pi.single 2 2 =
        S (r - Pi.single 1 2) from funext fun i => by
          fin_cases i <;> simp [hS, slotCoord, add_comm], S.injective.mem_set_image]
      rfl)
    (fun x => funext fun i => by fin_cases i <;> simp [hπ₂, hseat])
    dR hη₀ hη4 hX hY ha (cellCoord_nonpos hη4 le_rfl) (one_le_cellCoord hη4 le_rfl)
    (marginClamp_cellCoord hη₀.le hη4) B1 B2 B3 B4 B6 B7 C1 C2
    (fun y hy => (C5 y hy).trans (B5 y hy).symm)
    (fun x y => (mateMark_congr_height X Y x _ (.inr ⟨⟨by norm_num, by norm_num⟩, le_rfl,
      by norm_num⟩) (by norm_num)).trans (B8 x y))
    fun x y => (mateMark_congr_height X Y x _ (.inr ⟨⟨by norm_num, by norm_num⟩, by norm_num,
      le_rfl⟩) (by norm_num)).trans (C8 x y)
  -- the ball above
  have cs : ∀ y, (y ≤ -1 / 4 ∨ 5 / 4 ≤ y) → cellCoord η y = y := fun y hy =>
    cellCoord_of_outside hη₀.le (hy.imp (fun h => by linarith) fun h => by linarith)
  obtain ⟨τe, Fe, hτe, τe₀, τe₁, hFe, he⟩ := P.exists_isFrameNormal_band (X := X) (Y := Y) (k := 4)
    (φ := bendSqueezeTop η) (ζ := innerCoord) (R' := univ) (π' := p)
    (c := fun x => cellCoord η (cellCoord η x)) (S := fun y => T₂ (cellCoord η y))
    (T := fun y => T₃ (cellCoord η y)) (P.isFramedNormal_evStrip Y Xd)
    (isCellData_balls (evMark_clamp Y) fun r => Xd.drawing_clamp FoldedLabel.glyph (r 0) (r 1))
    tp tm ts (by rw [tout (-1) (.inl (by norm_num))]; norm_num)
    (by rw [tout (3 + 1) (.inr (by norm_num))]; norm_num)
    ((IsPiecewiseAffine.id.const_mul 2).sub (IsPiecewiseAffine.const _))
    (fun s t h => by simp only [innerCoord]; linarith)
    (fun t => ⟨(t + 1 / 2) / 2, by simp only [innerCoord]; ring⟩)
    (by simp only [innerCoord]; norm_num) (by simp only [innerCoord]; norm_num)
    ⟨by norm_num, le_rfl⟩
    (fun r => by
      rw [mateBand_ev X Y hη₀ hη hX2 hY2]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl))
    (fun r => by simp) (fun x => isEmpty_empty.elim x)
    ⟨mateBand_clamp ⟨by norm_num, le_rfl⟩, fun r hr => absurd (mem_univ r) hr,
      fun x => isEmpty_empty.elim x⟩
    hη₀ hη4 hX hY hcc
    ((ha.mono.monotone (cellCoord_nonpos hη4 le_rfl)).trans ha.zero_lt.le)
    (ha.lt_one.le.trans (ha.mono.monotone (one_le_cellCoord hη4 le_rfl)))
    (fun x => by rw [marginClamp_cellCoord hη₀.le hη4, marginClamp_cellCoord hη₀.le hη4])
    (C1.comp ha.pa) (C2.comp ha.mono) (fun y hy => by rw [cs y (.inl hy), C3 y hy])
    (fun y hy => by rw [cs y (.inr hy), C4 y hy]) ((C2 ha.zero_lt).trans C6)
    (C7.trans (C2 ha.lt_one)) (D1.comp ha.pa) (D2.comp ha.mono)
    (fun y hy => by
      have h' : cellCoord η y ≤ 0 ∨ 1 ≤ cellCoord η y :=
        hy.imp (fun h => (ha.mono.monotone h).trans ha.zero_lt.le)
          fun h => ha.lt_one.le.trans (ha.mono.monotone h)
      exact (D5 _ h').trans (C5 _ h').symm)
    (fun x y => (C8 x _).trans (hZ₂'.drawing_cellCoord_right hη₀.le hη4 x y))
    fun x y => by norm_num; exact (D8 x _).trans (hXd'.drawing_cellCoord_right hη₀.le hη4 x y)
  -- the two lower rows
  obtain ⟨F₂, hF₂, hg₂⟩ :=
    exists_isFrameNormal_vcomp FoldedLabel.glyph hglyph P.toPresentation hη₀ hη4 hYd' hZ₁' hZ₂'
  have e1 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 2 * ((0 : ℕ) : ℝ) + 1] : Fin 3 → ℝ) = ![1, 3, 1] := by
    norm_num
  have e1' : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  have dC : IsCellData ![1, 3, 1] (mateBand X Y 0) univ p :=
    ⟨mateBand_clamp ⟨le_rfl, by norm_num⟩, fun r hr => absurd (mem_univ r) hr,
      fun x => isEmpty_empty.elim x⟩
  obtain ⟨τl, bl, Fl, hτl, hbl, hbl₁, -, τl₁, hFl, hlow⟩ := IsFrameNormal.fill_rows
    (isTame_sphereMark _ hglyph Yd Z₁) (isRegularPicture_sphereMark _ hglyph Yd Z₁).steady
    (isTame_sphereMark _ hglyph Z₁ Z₂) (isRegularPicture_sphereMark _ hglyph Z₁ Z₂).steady
    hη₀ hη4 one_pos ha (m := 0) (by simpa using ha) (by simp [cellCoord]; grind)
    hτc hτm (fun y => (τc₁ y).trans (τm₀ y).symm) hFc hFm hF₂ hg₂ (fun r _ => rfl)
    (by rw [e1]; rw [e1'] at hc; exact hc) (by rw [e1]; exact dC)
    hmid (by rw [e1']; exact dR)
  have e2 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 2 * (((0 : ℕ) : ℝ) + 1) + 1] : Fin 3 → ℝ) =
      ![1, 3, 3] := by
    norm_num
  have e2' : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 2 * ((1 : ℕ) : ℝ) + 1] : Fin 3 → ℝ) = ![1, 3, 3] := by
    norm_num
  have dlow := dR.beside dC (i := 2) (n := 0) (m := 0) (hi := ![1, 3, 3]) (by simp) (by simp)
    (by simp; norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    fun j hj => by fin_cases j <;> simp at hj ⊢
  set πl := fun x => π₂ x + Pi.single 2 2 with hπl
  have eπl : (fun x => π₂ x + Pi.single 2 (2 * ((0 : ℕ) : ℝ) + 2)) = πl := by simp [hπl]
  rw [e2, eπl] at hlow
  have hlow' := hlow.leftUnitor_inv
  have dl : IsCellData ![1, 3, 3] (besideMark 2 0 (mateBand X Y 0) (mateBand X Y 2))
      (besidePart 2 0 univ R₂) πl := by
    refine ⟨dlow.cell, dlow.part, fun x => ⟨fun i => ?_, fun i => ?_⟩⟩
    · have := (dR.place x).1 i; fin_cases i <;> simp [hπl] at this ⊢ <;> linarith
    · have := (dR.place x).2 i; fin_cases i <;> simp [hπl] at this ⊢ <;> linarith
  -- all three rows
  obtain ⟨F₃, hF₃, hg₃⟩ :=
    exists_isFrameNormal_vcomp FoldedLabel.glyph hglyph P.toPresentation hη₀ hη4 hYd' hZ₂' hXd'
  have dE : IsCellData ![1, 3, 1] (mateBand X Y 4) univ p :=
    ⟨mateBand_clamp ⟨by norm_num, le_rfl⟩, fun r hr => absurd (mem_univ r) hr,
      fun x => isEmpty_empty.elim x⟩
  obtain ⟨τ, bt, F, -, -, -, -, -, -, hall⟩ := IsFrameNormal.fill_rows
    (isTame_sphereMark _ hglyph Yd Z₂) (isRegularPicture_sphereMark _ hglyph Yd Z₂).steady
    (isTame_sphereMark _ hglyph Z₂ Xd) (isRegularPicture_sphereMark _ hglyph Z₂ Xd).steady
    hη₀ hη4 one_pos hcc (m := 1) (by simpa using hbl) (by simpa using hbl₁) hτl hτe
    (fun y => ((τl₁ y).trans (τm₁ _)).trans (τe₀ y).symm) hFl hFe hF₃ hg₃ (fun r _ => rfl)
    (by rw [e2']; exact hlow') (by rw [e2']; exact dl) he (by rw [e1']; exact dE)
  have e3 : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 2 * (((1 : ℕ) : ℝ) + 1) + 1] : Fin 3 → ℝ) =
      ![1, 3, 5] := by
    norm_num
  have eR : besidePart 2 1 (besidePart 2 0 univ R₂) univ = S '' offCube := by
    ext r
    obtain ⟨q, rfl⟩ := S.surjective r
    rw [S.injective.mem_set_image]
    simp only [besidePart, hR₂, mem_ofPred_eq, mem_univ, and_true]
    norm_num
    simp only [hS, Matrix.cons_val]
    by_cases h : q ∈ offCube
    · simp only [h, and_true, iff_true]
      grind
    · have := (notMem_offCube.1 h 2)
      simp only [h, and_false, iff_false]
      grind
  rw [e3, mateMark_rows, eR] at hall
  refine ⟨F, ?_⟩
  refine Eq.mpr (congrArg (IsFrameNormal · _ _ _ _ _ _ _ _)
    (P.dualGrayBordisms.mate_eq hB X Y)) ?_
  have eπ : πl = fun x => S (seat x) := funext fun x => funext fun i => by
    fin_cases i <;> simp [hπl, hπ₂, hS, slotCoord, add_comm, Matrix.vecHead, Matrix.vecTail]
  rw [eπ] at hall
  exact hall.rightUnitor_inv

/-- The mate is the shell of the turned sphere. -/
theorem isTurnedShell_mate (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent)
    (X Y : FoldedSequence f g) : P.IsTurnedShell (P.dualGrayBordisms.mate hB X Y) := by
  obtain ⟨η, S, hη₀, hη, hX, hY, hS, h⟩ := P.exists_isFramedNormal_mate hB X Y
  exact isTurnedShell_of_mateMark hη₀ hη hX hY hS h

end DualPresentation

end DefectTQFT

end
