/-
The coevaluation of a composite.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevId
import Canon.Lemmas.DefectTQFT.Gray.Bend.InsideBalls
import Canon.Lemmas.DefectTQFT.Gray.Bend.NestMark
import Canon.Lemmas.DefectTQFT.Gray.Bend.Zigzag

/-!
# The coevaluation of a composite

The valley of a composite and the valley of the second diagram stacked under that of the first
between two strips are in normal form in one picture of nested valleys on five columns, so their
balls are equal.

## Main results

* `DefectTQFT.DualPresentation.coevBall_comp`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g h : SurfaceWord A.data a b}

/-- The middle coordinate that spreads a valley over five columns: at the bottom the outer valley
alone, at the top the valley of the composite. -/
def nestCoord (ε η : ℝ) (τ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  5 / 2 + oddExt (fun e => blend 4 (p.2 - 5 / 2) (max (nestRamp η e) (nestWidth ε e))
    (nestDepth ε η τ (1, e))) (2 * p.1 - 1)

/-- Increasing functions that agree on the half line have the same odd continuation. -/
theorem oddExt_congr {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) (h₀ : φ 0 = 0)
    (h : ∀ e, 0 ≤ e → φ e = ψ e) : oddExt φ = oddExt ψ := by
  have hψ₀ : ψ 0 = 0 := (h 0 le_rfl).symm.trans h₀
  have key : ∀ e, max 0 (φ e) = max 0 (ψ e) := fun e => by
    rcases le_total 0 e with he | he
    · rw [h e he]
    · rw [max_eq_left ((hφ.monotone he).trans_eq h₀), max_eq_left ((hψ.monotone he).trans_eq hψ₀)]
  funext w
  simp only [oddExt, key]

section Coord

variable {θ ε η : ℝ} {τ : ℝ → ℝ} (hp : IsPiecewiseAffine τ) (hτ : StrictMono τ) (h0 : τ 0 = 0)
  (h1 : τ 1 = 3) (hlow : ∀ y ≤ 0, y - 1 ≤ τ y) (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1 / 4)
include hp hτ h0 h1 hlow hε hη hη₁

/-- The middle coordinate of nested valleys has the properties needed to stack. -/
theorem nestCoord_properties :
    IsPiecewiseAffine (nestCoord ε η τ) ∧
    (∀ Z, StrictMono fun y => nestCoord ε η τ (y, Z)) ∧
    (∀ Z, Function.Surjective fun y => nestCoord ε η τ (y, Z)) ∧
    (∀ Z, nestCoord ε η τ (0, Z) = -3 / 2 ∧ nestCoord ε η τ (1, Z) = 13 / 2) ∧
    (∀ Z, nestCoord ε η τ (η / 4, Z) ≤ 0 ∧ 5 ≤ nestCoord ε η τ (1 - η / 4, Z)) ∧
    (∀ y Z, Z ≤ 5 / 2 → nestCoord ε η τ (y, Z) =
      5 / 2 + oddExt (fun e => max (nestRamp η e) (nestWidth ε e)) (2 * y - 1)) ∧
    ∀ y Z, 7 / 2 ≤ Z → nestCoord ε η τ (y, Z) =
      5 / 2 + oddExt (fun e => nestDepth ε η τ (1, e)) (2 * y - 1) := by
  set D₁ : ℝ → ℝ := fun e => max (nestRamp η e) (nestWidth ε e) with hD₁
  set D₂ : ℝ → ℝ := fun e => nestDepth ε η τ (1, e) with hD₂
  have m₁ : StrictMono D₁ := fun e e' h =>
    max_lt_max (strictMono_nestRamp hη h) (strictMono_nestWidth hε h)
  have m₂ : StrictMono D₂ := strictMono_nestDepth hε hη hτ 1
  have hr0 : nestRamp η 0 ≤ 0 := nestRamp_nonpos hη (by linarith)
  have z₁ : D₁ 0 = 0 := by
    simp only [hD₁, nestWidth, zero_div, zero_add, min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact max_eq_right hr0
  have z₂ : D₂ 0 = 0 := nestDepth_zero hε hη hη₁ 1
  have r1 : nestRamp η 1 = 4 := by simp [nestRamp]
  have ramp : ∀ e, 1 ≤ e → D₁ e = nestRamp η e ∧ D₂ e = nestRamp η e := fun e he => by
    refine ⟨max_eq_left ((min_le_right _ _).trans ?_),
      nestDepth_eq_ramp hη hτ hlow hη₁ h1.le (.inr ⟨he, rfl⟩)⟩
    have : 12 ≤ 3 / η := by rw [le_div_iff₀ hη]; linarith
    simp only [nestRamp]
    nlinarith
  have gap : ∀ e, 0 ≤ e → |D₁ e - D₂ e| ≤ 4 := fun e he => by
    rcases le_total 1 e with h | h
    · rw [(ramp e h).1, (ramp e h).2, sub_self, abs_zero]
      norm_num
    · have a₁ : D₁ e ≤ 4 := max_le (((strictMono_nestRamp hη).monotone h).trans_eq r1)
        ((min_le_right _ _).trans (by linarith))
      have a₂ : D₂ e ≤ 4 := nestDepth_le_four hη hτ h0 h1 h
      have b₁ := z₁.symm.trans_le (m₁.monotone he)
      have b₂ := z₂.symm.trans_le (m₂.monotone he)
      rw [abs_le]
      constructor <;> linarith
  have mb : ∀ Z, StrictMono fun e => blend 4 (Z - 5 / 2) (D₁ e) (D₂ e) := fun Z =>
    blend_strictMono 4 _ m₁ m₂
  have zb : ∀ Z, blend 4 (Z - 5 / 2) (D₁ 0) (D₂ 0) = 0 := fun Z => by rw [z₁, z₂, blend_self]
  have pD₁ : IsPiecewiseAffine D₁ :=
    (((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const (1 : ℝ))).const_mul (3 / η)).add
      (IsPiecewiseAffine.const (4 : ℝ))).max (isPiecewiseAffine_nestWidth ε)
  have pD₂ : IsPiecewiseAffine D₂ := (isPiecewiseAffine_nestDepth hp ε η).comp
    ((IsPiecewiseAffine.const (1 : ℝ)).prodMk IsPiecewiseAffine.id)
  have pw : IsPiecewiseAffine fun p : ℝ × ℝ => 2 * p.1 - 1 :=
    (IsPiecewiseAffine.fst.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 : ℝ))
  have pB : ∀ {w : ℝ × ℝ → ℝ}, IsPiecewiseAffine w →
      IsPiecewiseAffine fun p : ℝ × ℝ => blend 4 (p.2 - 5 / 2) (D₁ (w p)) (D₂ (w p)) := fun hw =>
    IsPiecewiseAffine.blend 4 (IsPiecewiseAffine.snd.sub (IsPiecewiseAffine.const (5 / 2 : ℝ)))
      (pD₁.comp hw) (pD₂.comp hw)
  have pa : IsPiecewiseAffine (nestCoord ε η τ) := by
    refine (IsPiecewiseAffine.const (5 / 2 : ℝ)).add
      (((IsPiecewiseAffine.const (0 : ℝ)).max (pB pw)).sub
        ((IsPiecewiseAffine.const (0 : ℝ)).max (pB ?_)))
    simpa using (IsPiecewiseAffine.const (0 : ℝ)).sub pw
  have edge : ∀ Z w, 1 ≤ |w| →
      |oddExt (fun e => blend 4 (Z - 5 / 2) (D₁ e) (D₂ e)) w| = nestRamp η |w| := fun Z w hw => by
    rw [abs_oddExt (mb Z) (zb Z), (ramp _ hw).1, (ramp _ hw).2, blend_self]
  have near : ∀ Z w, |w| = 1 - η / 2 →
      5 / 2 ≤ |oddExt (fun e => blend 4 (Z - 5 / 2) (D₁ e) (D₂ e)) w| := fun Z w hw => by
    rw [abs_oddExt (mb Z) (zb Z), hw]
    have e : nestRamp η (1 - η / 2) = 5 / 2 := by simp only [nestRamp]; field_simp; ring
    exact e.symm.trans_le ((le_min (le_max_left _ _) (le_max_left _ _)).trans
      (blend_mem_uIcc _ _ _ _).1)
  refine ⟨pa, fun Z y y' h => ?_, fun Z => ?_, fun Z => ⟨?_, ?_⟩, fun Z => ⟨?_, ?_⟩,
    fun y Z hZ => ?_, fun y Z hZ => ?_⟩
  · have := strictMono_oddExt (mb Z) (zb Z) (show 2 * y - 1 < 2 * y' - 1 by linarith)
    simp only [nestCoord]
    linarith
  · intro v
    obtain ⟨w, hw⟩ := surjective_oddExt (mb Z) (zb Z)
      (((pB IsPiecewiseAffine.fst).continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => Z)))) (fun M => by
        obtain ⟨e, he⟩ := exists_le_nestRamp hη M
        exact ⟨e, he.trans ((le_min (le_max_left _ _) (le_max_left _ _)).trans
          (blend_mem_uIcc _ _ _ _).1)⟩) (v - 5 / 2)
    exact ⟨(w + 1) / 2, by
      simp only [nestCoord]
      rw [show 2 * ((w + 1) / 2) - 1 = w by ring]
      linarith⟩
  · have h := edge Z (-1) (by norm_num)
    rw [abs_of_nonpos ((oddExt_nonpos_iff (mb Z) (zb Z) _).2 (by norm_num))] at h
    norm_num [r1] at h
    simp only [nestCoord]
    norm_num
    linarith
  · have h := edge Z 1 (by norm_num)
    rw [abs_of_nonneg (le_of_not_ge fun h => by
      have := (oddExt_nonpos_iff (mb Z) (zb Z) 1).1 h; norm_num at this)] at h
    norm_num [r1] at h
    simp only [nestCoord]
    norm_num
    linarith
  · have h := near Z (2 * (η / 4) - 1) (by rw [abs_of_nonpos (by linarith)]; ring)
    rw [abs_of_nonpos ((oddExt_nonpos_iff (mb Z) (zb Z) _).2 (by linarith))] at h
    simp only [nestCoord]
    linarith
  · have h := near Z (2 * (1 - η / 4) - 1) (by rw [abs_of_nonneg (by linarith)]; ring)
    rw [abs_of_nonneg (le_of_not_ge fun h => by
      have := (oddExt_nonpos_iff (mb Z) (zb Z) _).1 h; linarith)] at h
    simp only [nestCoord]
    linarith
  · simp only [nestCoord]
    rw [oddExt_congr (mb Z) m₁ (zb Z) fun e he =>
      blend_eq_left ((gap e he).trans (by linarith))]
  · have e : ∀ x y : ℝ, blend 4 (Z - 5 / 2) x y = y := fun x y => by
      rw [blend, max_eq_right (show 4 * (1 - (Z - 5 / 2)) ≤ 0 by linarith), sub_zero, add_zero,
        min_eq_right (le_max_right _ _)]
    simp only [nestCoord, e]
    rfl

end Coord

section Nest

variable {X : FoldedSequence f g} {Y : FoldedSequence g h} {θ ε η : ℝ} {τ : ℝ → ℝ}
  (hXθ : StepSequence.HasMargin FoldedLabel.glyph θ X)
  (hYθ : StepSequence.HasMargin FoldedLabel.glyph θ Y) (hθ₀ : 0 < θ) (hθ : θ ≤ 1 / 4)
  (hε : 0 < ε) (hεθ : ε ≤ θ / 3)
include hXθ hYθ hθ₀ hθ hε hεθ

/-- A nested picture only sees the nearest point of its box. -/
theorem nestMark_boxClamp (r : Fin 3 → ℝ) :
    nestMark ε X Y (boxClamp 0 ![1, 5, 7 / 2] r) = nestMark ε X Y r := by
  obtain ⟨width, across, -⟩ := nestMark_properties (ε := ε) hXθ hYθ hθ₀ hθ hε hεθ
  conv_rhs => rw [show r = ![r 0, r 1, r 2] from funext fun i => by fin_cases i <;> rfl]
  have ec : boxClamp 0 ![1, 5, 7 / 2] r =
      ![max 0 (min 1 (r 0)), max 0 (min 5 (r 1)), max 0 (min (7 / 2) (r 2))] := by
    funext i; fin_cases i <;> simp [boxClamp]
  rw [ec, width (max 0 (min 1 (r 0))) (r 1) (max 0 (min (7 / 2) (r 2))),
    across θ le_rfl (max 0 (min 1 (r 0))) (r 0) (r 1) (max 0 (min (7 / 2) (r 2)))
      (by simp only [marginClamp]; grind)]
  have e : ∀ z d, nestLevel ε d (max 0 (min (7 / 2) z)) = nestLevel ε d z := fun z d => by
    have c₁ : max 0 (min (7 / 2) z) < 5 / 2 ↔ z < 5 / 2 := by constructor <;> intro <;> grind
    have c₂ : max 0 (min 1 (max 0 (min (7 / 2) z))) = max 0 (min 1 z) := by grind
    have c₃ : max 0 (min 1 (max 0 (min (7 / 2) z) - 5 / 2)) = max 0 (min 1 (z - 5 / 2)) := by grind
    simp only [nestLevel, c₁, c₂, c₃]
  simp only [nestMark_apply, e]

variable (hp : IsPiecewiseAffine τ) (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ 1 = 3)
  (hlow : ∀ y ≤ 0, y - 1 ≤ τ y) (hη : 0 < η) (hηθ : η ≤ θ / 2) (hητ : τ (2 * η) ≤ θ)
  (hdraw : ∀ x y, (StepSequence.comp X Y).drawing FoldedLabel.glyph x y =
    StepSequence.columns FoldedLabel.glyph X Y x (τ y))
include hp hτ h0 h1 hlow hη hηθ hητ hdraw

/-- Along the middle coordinate of nested valleys their picture reads the last word at the bottom
and at the sides, the valley of the second diagram in between and that of the composite at the
top. -/
theorem nestMark_readings :
    (∀ x y Z, Z ≤ 0 → nestMark ε X Y ![x, nestCoord ε η τ (y, Z), Z] = h.drawing x) ∧
    (∀ x y Z, Z ∈ Icc (1 : ℝ) (5 / 2) → nestMark ε X Y ![x, nestCoord ε η τ (y, Z), Z] =
      (StepSequence.comp (FoldedSequence.dagger Y) Y).drawing FoldedLabel.glyph x y) ∧
    (∀ x y Z, 7 / 2 ≤ Z → nestMark ε X Y ![x, nestCoord ε η τ (y, Z), Z] =
      (StepSequence.comp (FoldedSequence.dagger (StepSequence.comp X Y))
        (StepSequence.comp X Y)).drawing FoldedLabel.glyph x y) ∧
    ∀ x y Z, y ≤ η ∨ 1 - η ≤ y →
      nestMark ε X Y ![x, nestCoord ε η τ (y, Z), Z] = h.drawing x := by
  have hη₄ : η ≤ 1 / 4 := by linarith
  obtain ⟨-, -, -, -, -, tlow, thigh⟩ := nestCoord_properties hp hτ h0 h1 hlow hε hη hη₄
  set Γ := nestMark ε X Y with hΓ
  set Y' := FoldedSequence.dagger Y with hY'
  have bottom : ∀ x y Z, Z ≤ 0 → Γ ![x, nestCoord ε η τ (y, Z), Z] = h.drawing x :=
    fun x y Z hZ => by
    refine nestMark_of_le hXθ hYθ hθ₀ hθ ?_
    rw [nestLevel, if_pos (by linarith), max_eq_left ((min_le_right _ _).trans hZ)]
    have : 0 ≤ nestDrop ε |nestCoord ε η τ (y, Z) - 5 / 2| :=
      le_max_of_le_left (mul_nonneg hε.le (abs_nonneg _))
    linarith
  have side : ∀ x y Z, y ≤ η ∨ 1 - η ≤ y → Γ ![x, nestCoord ε η τ (y, Z), Z] = h.drawing x :=
    fun x y Z hy => by
    refine nestMark_of_le hXθ hYθ hθ₀ hθ (nestLevel_le hθ ?_)
    have he : 1 - 2 * η ≤ |2 * y - 1| := by grind
    have m₁ : StrictMono fun e => max (nestRamp η e) (nestWidth ε e) := fun e e' h =>
      max_lt_max (strictMono_nestRamp hη h) (strictMono_nestWidth hε h)
    have m₂ := strictMono_nestDepth (η := η) hε hη hτ 1
    have zb : blend 4 (Z - 5 / 2) (max (nestRamp η 0) (nestWidth ε 0)) (nestDepth ε η τ (1, 0)) =
        0 := by
      rw [nestDepth_zero hε hη hη₄, show nestWidth ε 0 = 0 by norm_num [nestWidth],
        max_eq_right (nestRamp_nonpos hη (by linarith)), blend_self]
    rw [show nestCoord ε η τ (y, Z) - 5 / 2 = oddExt (fun e => blend 4 (Z - 5 / 2)
      (max (nestRamp η e) (nestWidth ε e)) (nestDepth ε η τ (1, e))) (2 * y - 1) by
        simp [nestCoord], abs_oddExt (blend_strictMono 4 _ m₁ m₂) zb]
    refine le_trans (le_min ?_ (le_nestDepth_of_margin hε hτ h1 hεθ hθ hητ he))
      (blend_mem_uIcc _ _ _ _).1
    refine le_max_of_le_right (le_min ?_ (by linarith))
    rw [le_div_iff₀ hε]
    nlinarith
  have middle : ∀ x y Z, Z ∈ Icc (1 : ℝ) (5 / 2) → Γ ![x, nestCoord ε η τ (y, Z), Z] =
      (StepSequence.comp Y' Y).drawing FoldedLabel.glyph x y := fun x y Z hZ => by
    rw [tlow y Z hZ.2]
    set D₁ : ℝ → ℝ := fun e => max (nestRamp η e) (nestWidth ε e) with hD₁
    have m₁ : StrictMono D₁ := fun e e' h =>
      max_lt_max (strictMono_nestRamp hη h) (strictMono_nestWidth hε h)
    have z₁ : D₁ 0 = 0 := by
      simp only [hD₁, show nestWidth ε 0 = 0 by norm_num [nestWidth]]
      exact max_eq_right (nestRamp_nonpos hη (by linarith))
    have hup : 5 / 2 + oddExt D₁ (2 * y - 1) ≤ 5 / 2 ↔ y ≤ 1 / 2 := by
      rw [add_le_iff_nonpos_right, oddExt_nonpos_iff m₁ z₁]
      constructor <;> intro <;> linarith
    obtain ⟨q₁, q₂⟩ := nestLevel_middle (θ := θ) hε hεθ hθ
      (abs_nonneg (5 / 2 + oddExt D₁ (2 * y - 1) - 5 / 2)) hZ
    have hval : marginClamp θ (1 - nestDrop ε (D₁ |2 * y - 1|)) =
          marginClamp θ (1 - |2 * y - 1|) ∧
        marginClamp θ (1 - nestDrop ε (D₁ |2 * y - 1|) - 2) =
          marginClamp θ (1 - |2 * y - 1| - 2) := by
      simp only [hD₁]
      rw [(monotone_nestDrop hε).map_max, nestDrop_nestWidth hε]
      rcases le_total (1 - 2 * η) |2 * y - 1| with h | h
      · have := le_max_right (nestDrop ε (nestRamp η |2 * y - 1|)) |2 * y - 1|
        constructor <;> rw [marginClamp_eq_low (by linarith), marginClamp_eq_low (by linarith)]
      · rw [max_eq_right]
        · exact ⟨rfl, rfl⟩
        · exact ((monotone_nestDrop hε) (nestRamp_nonpos hη h)).trans
            (le_trans (by norm_num [nestDrop]) (abs_nonneg _))
    rw [add_sub_cancel_left, abs_oddExt m₁ z₁] at q₁ q₂
    erw [drawing_dagger_comp_level]
    erw [hΓ, nestMark_apply]
    rw [add_sub_cancel_left, abs_oddExt m₁ z₁,
      columns_congr hXθ hYθ hθ₀ hθ (q₁.trans hval.1) (q₂.trans hval.2)]
    have hlt : 1 - |2 * y - 1| < 3 / 2 := by linarith [abs_nonneg (2 * y - 1)]
    simp only [hup, StepSequence.columns, if_neg (not_le.2 hlt)]
  refine ⟨bottom, middle, fun x y Z hZ => ?_, side⟩
  rw [thigh y Z hZ]
  erw [drawing_dagger_comp_level]
  rw [hΓ]
  exact nestMark_nestDepth hXθ hYθ hθ₀ hθ hε hεθ hτ h0 h1 hη hη₄ hητ hdraw
    ⟨zero_le_one, le_rfl⟩ (by rw [h1]; constructor <;> intro <;> linarith)
    (fun h => by rw [h1] at h; norm_num at h)
    (fun _ => by rw [h1, min_eq_left (by linarith)]; norm_num) x

/-- A valley of a composite in framed normal form is one in the picture of nested valleys. -/
theorem isFramedNormal_nest_of_valley {N : DefectObj D} {u : DefectObj.empty D ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}
    (hC : IsFramedNormal u ψ ν 0 1 (coevMark (StepSequence.comp X Y : FoldedSequence f h)) univ
      fun _ => 0) (hτs : Function.Surjective τ) :
    IsFramedNormal u ψ ν 0 ![1, 5, 7 / 2] (nestMark ε X Y) univ fun _ => 0 := by
  have hη₁ : η ≤ 1 / 4 := by linarith
  set Γ := nestMark ε X Y with hΓ
  have hbr : IsPiecewiseAffine bendRise := (IsPiecewiseAffine.const (0 : ℝ)).max
    ((IsPiecewiseAffine.const (1 : ℝ)).min
      ((IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const _)))
  have hl : ∀ z, bendRise z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set bΨ : ℝ × ℝ → ℝ := fun p =>
    5 / 2 + oddExt (fun e => nestDepth ε η τ (bendRise p.2, e)) (2 * p.1 - 1) with hbΨ
  set Zm : ℝ → ℝ := fun R => R + 1 / 2 * max 0 (min 1 (R - 1)) with hZm
  set cΨ : ℝ → ℝ := fun z => Zm (τ (innerCoord z)) with hcΨ
  have hbp : IsPiecewiseAffine bΨ := by
    have pd : ∀ {w : ℝ × ℝ → ℝ}, IsPiecewiseAffine w →
        IsPiecewiseAffine fun p : ℝ × ℝ => nestDepth ε η τ (bendRise p.2, w p) := fun hw =>
      (isPiecewiseAffine_nestDepth hp ε η).comp ((hbr.comp IsPiecewiseAffine.snd).prodMk hw)
    have pw : IsPiecewiseAffine fun p : ℝ × ℝ => 2 * p.1 - 1 :=
      (IsPiecewiseAffine.fst.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 : ℝ))
    refine (IsPiecewiseAffine.const (5 / 2 : ℝ)).add
      (((IsPiecewiseAffine.const (0 : ℝ)).max (pd pw)).sub
        ((IsPiecewiseAffine.const (0 : ℝ)).max (pd ?_)))
    simpa using (IsPiecewiseAffine.const (0 : ℝ)).sub pw
  have hZp : IsPiecewiseAffine Zm := IsPiecewiseAffine.id.add
    (((IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const (1 : ℝ)).min
      (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const (1 : ℝ))))).const_mul (1 / 2))
  have hZmono : StrictMono Zm := fun R R' h => by simp only [hZm]; grind
  have him : StrictMono innerCoord := fun x y hxy => by simp only [innerCoord]; linarith
  have hcs : Function.Surjective cΨ := fun v => by
    obtain ⟨R, hR⟩ : ∃ R, Zm R = v := mem_range_of_exists_le_of_exists_ge hZp.continuous
      ⟨min 0 v, by simp only [hZm]; grind⟩ ⟨max 2 v, by simp only [hZm]; grind⟩
    obtain ⟨w, hw⟩ := hτs R
    exact ⟨(w + 1 / 2) / 2, by
      simp only [hcΨ]
      rw [show innerCoord ((w + 1 / 2) / 2) = w by simp only [innerCoord]; ring, hw, hR]⟩
  have hDm : ∀ z, StrictMono fun e => nestDepth ε η τ (bendRise z, e) := fun z =>
    strictMono_nestDepth hε hη hτ _
  have hD0 : ∀ z, nestDepth ε η τ (bendRise z, 0) = 0 := fun z => nestDepth_zero hε hη hη₁ _
  obtain ⟨Ψ, hΨ, hΨq⟩ := exists_triangular (a := fun p => p.1) (b := bΨ) (c := cΨ)
    IsPiecewiseAffine.fst (fun _ _ => strictMono_id) (fun _ _ => Function.surjective_id) hbp
    (fun z u u' huu => by
      have := strictMono_oddExt (hDm z) (hD0 z) (show 2 * u - 1 < 2 * u' - 1 by linarith)
      simp only [hbΨ]
      linarith)
    (fun z v => by
      obtain ⟨w, hw⟩ := surjective_oddExt (hDm z) (hD0 z)
        ((isPiecewiseAffine_nestDepth hp ε η).continuous.comp
          ((continuous_const : Continuous fun _ : ℝ => bendRise z).prodMk continuous_id))
        (fun M => (exists_le_nestRamp hη M).imp fun e he => he.trans (le_max_left _ _))
        (v - 5 / 2)
      exact ⟨(w + 1) / 2, by
        simp only [hbΨ]
        rw [show 2 * ((w + 1) / 2) - 1 = w by ring, hw]
        ring⟩)
    (hZp.comp (hp.comp ((IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const _))))
    (hZmono.comp (hτ.comp him)) hcs
  have h3 : ∀ z, nestDepth ε η τ (bendRise z, 3) = nestRamp η 3 := fun z =>
    nestDepth_eq_ramp hη hτ hlow hη₁ ((hτ.monotone (hl z).2).trans_eq h1)
      (.inl ⟨by norm_num, (hl z).1⟩)
  have h3' : ∀ z, nestDepth ε η τ (bendRise z, -3) ≤ 0 := fun z =>
    ((hDm z).monotone (by norm_num : (-3 : ℝ) ≤ 0)).trans_eq (hD0 z)
  have h3r : 5 / 2 < nestRamp η 3 := by
    have : 0 < 3 / η := by positivity
    simp only [nestRamp]
    linarith
  have hbL : ∀ z, bΨ (-1, z) = 5 / 2 - nestRamp η 3 := fun z => by
    simp only [hbΨ, oddExt]
    norm_num [h3 z, max_eq_left (h3' z), max_eq_right (by linarith : 0 ≤ nestRamp η 3)]
    ring
  have hbU : ∀ z, bΨ (2, z) = 5 / 2 + nestRamp η 3 := fun z => by
    simp only [hbΨ, oddExt]
    norm_num [h3 z, max_eq_left (h3' z), max_eq_right (by linarith : 0 ≤ nestRamp η 3)]
  have key := IsFramedNormal.transport (G' := Γ) (R' := univ) (lo' := 0) (hi' := ![1, 5, 7 / 2])
    hC hΨ (L := fun _ => -1) (U := fun _ => 2)
    (fun i => by fin_cases i <;> norm_num) (fun i => by simp) (fun i => by simp)
    (fun r i hr => ?_) (fun r i hr => ?_) (fun i => ?_) (fun i => ?_)
    (coevMark_clamp (StepSequence.comp X Y : FoldedSequence f h))
    (fun r hr => absurd (mem_univ r) hr) (fun x => isEmpty_empty.elim x) (fun r => ?_)
    fun r => iff_of_true trivial trivial
  · rwa [show (fun x : (DefectObj.empty D).complex.Space => Ψ ((fun _ => 0) x)) = fun _ => 0 from
      funext fun x => isEmpty_empty.elim x] at key
  · fin_cases i <;> simp at hr <;> simp [hΨq, hr, hbL]
  · fin_cases i <;> simp at hr <;> simp [hΨq, hr, hbU]
  · fin_cases i
    · simp [hΨq]
    · simp [hΨq, hbL]; linarith
    · simp [hΨq, hcΨ]
      have := hZmono ((hτ (show innerCoord (-1) < 0 by norm_num [innerCoord])).trans_eq h0)
      exact this.trans_eq (by norm_num [hZm])
  · fin_cases i
    · simp [hΨq]
    · simp [hΨq, hbU]; linarith
    · simp [hΨq, hcΨ]
      have := hZmono (h1.symm.trans_lt (hτ (show (1 : ℝ) < innerCoord 2 by norm_num [innerCoord])))
      exact this.trans_eq' (by norm_num [hZm])
  · rw [hΨq, hΓ]
    simp only [hbΨ, hcΨ]
    have hRl : τ (bendRise (r 2)) = max 0 (min 3 (τ (innerCoord (r 2)))) := by
      rw [bendRise, hτ.monotone.map_max, hτ.monotone.map_min, h0, h1]
    refine (nestMark_nestDepth hXθ hYθ hθ₀ hθ hε hεθ hτ h0 h1 hη hη₁ hητ hdraw
      (l := bendRise (r 2)) (hl _) ?_ ?_ ?_ (r 0)).trans ?_
    · rw [hRl]; simp only [hZm]; grind
    · intro h; rw [hRl] at h ⊢; simp only [hZm]; grind
    · intro h; rw [hRl] at h ⊢; simp only [hZm]; grind
    · simp [coevMark, valleyMark, bendRise, innerClamp]

omit hXθ hYθ hθ₀ hp hτ h0 h1 hlow hη hηθ hητ hdraw in
/-- A valley of the second diagram in framed normal form, spread over five columns. -/
theorem isFramedNormal_nest_low {N : DefectObj D} {u : DefectObj.empty D ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}
    (hY : IsFramedNormal u ψ ν 0 1 (coevMark Y) univ fun _ => 0) :
    IsFramedNormal u ψ ν 0 ![1, 2 * ((2 : ℕ) : ℝ) + 1, 1]
      (fun r => nestMark ε X Y ![r 0, r 1, max 0 (min 1 (r 2))]) univ fun _ => 0 := by
  refine IsFramedNormal.widen (W := 1) (H := fun w => 5 / 2 + oddExt (nestWidth ε) (2 * w - 1))
    (Γ := coevMark Y) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
    (fun r => by simpa using nestMark_low hε (by linarith) r)
  · rwa [show (![1, 1, 1] : Fin 3 → ℝ) = 1 from funext fun i => by fin_cases i <;> rfl]
  · have p : IsPiecewiseAffine fun w : ℝ => 2 * w - 1 :=
      (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 : ℝ))
    refine (IsPiecewiseAffine.const (5 / 2 : ℝ)).add (((IsPiecewiseAffine.const (0 : ℝ)).max
      ((isPiecewiseAffine_nestWidth ε).comp p)).sub ((IsPiecewiseAffine.const (0 : ℝ)).max
        ((isPiecewiseAffine_nestWidth ε).comp ?_)))
    simpa using (IsPiecewiseAffine.const (0 : ℝ)).sub p
  · intro w w' hw
    have := strictMono_oddExt (strictMono_nestWidth hε) (by norm_num [nestWidth])
      (show 2 * w - 1 < 2 * w' - 1 by linarith)
    simp only
    linarith
  · intro v
    obtain ⟨w, hw⟩ := surjective_oddExt (strictMono_nestWidth hε) (by norm_num [nestWidth])
      (isPiecewiseAffine_nestWidth ε).continuous
      (fun M => ⟨max (M * ε) (M - 3 / 2), le_min ((le_div_iff₀ hε).2 (le_max_left _ _))
        (by linarith [le_max_right (M * ε) (M - 3 / 2)])⟩) (v - 5 / 2)
    exact ⟨(w + 1) / 2, by simp only; rw [show 2 * ((w + 1) / 2) - 1 = w by ring, hw]; ring⟩
  · have h₃ : nestWidth ε 3 = 9 / 2 := by
      rw [nestWidth, min_eq_right ((le_div_iff₀ hε).2 (by linarith))]; norm_num
    norm_num [oddExt, h₃]
    rw [max_eq_left]
    · norm_num
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le)
  · have h₃ : nestWidth ε 3 = 9 / 2 := by
      rw [nestWidth, min_eq_right ((le_div_iff₀ hε).2 (by linarith))]; norm_num
    norm_num [oddExt, h₃]
    rw [max_eq_left]
    · norm_num
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le)
  · intro r
    rw [show (![1, 1, 1] : Fin 3 → ℝ) = 1 from funext fun i => by fin_cases i <;> rfl]
    exact coevMark_clamp Y r

end Nest

/-- A valley between two strips in framed normal form is the upper part of nested valleys. -/
theorem isFramedNormal_nest_high {X : FoldedSequence f g} {Y : FoldedSequence g h} {ε : ℝ}
    {N : DefectObj D} {u : DefectObj.empty D ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}
    (hu : IsFramedNormal u ψ ν 0 ![1, 2 * (((1 : ℕ) : ℝ) + 1) + 1, 1]
      (besideMark 1 1 (besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X))
        (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))) univ fun _ => 0) :
    IsFramedNormal u ψ ν 0 ![1, 2 * ((2 : ℕ) : ℝ) + 1, 1]
      (fun r => nestMark ε X Y ![r 0, r 1, 5 / 2 + max 0 (min 1 (r 2))]) univ fun _ => 0 := by
  refine IsFramedNormal.widen (H := id) hu IsPiecewiseAffine.id strictMono_id Function.surjective_id
    (by norm_num) (by norm_num) (by norm_num) (fun r => ?_)
    (fun r => by simpa using nestMark_high r)
  · have data : ∀ {hi : Fin 3 → ℝ} (Γ₀ : (Fin 3 → ℝ) → Mark D.Label),
        (∀ r, Γ₀ (boxClamp 0 hi r) = Γ₀ r) → IsCellData hi Γ₀ univ
          (fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ)) := fun Γ₀ c =>
      ⟨c, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩
    exact ((data (hi := 1) _ (productMark_boxClamp (FoldedSequence.dagger Y))).beside
      (data (hi := ![1, 3, 1]) _
      (besideMark_boxClamp (productMark_boxClamp Y) (coevMark_clamp X))) (i := 1) (n := 1) (m := 0)
      (hi := ![1, 2 * (((1 : ℕ) : ℝ) + 1) + 1, 1]) (by norm_num) (by simp) (by norm_num)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
      fun j hj => by fin_cases j <;> simp at hj ⊢).cell r

variable (P : DualPresentation A)

/-- The valley of the first diagram between two strips is in framed normal form in five
columns. -/
theorem DualPresentation.isFramedNormal_insideBalls {a b : A.data.D3}
    {f g h : SurfaceWord A.data a b} (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    let B := P.dualGrayBordisms
    IsFramedNormal (B.insideBalls (B.dagger Y) (B.coevBall X) Y)
      (fun x => ((P.sphereChart (B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y))
        (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y))).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph (B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y))
        (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y)))
      0 ![1, 2 * (((1 : ℕ) : ℝ) + 1) + 1, 1]
      (besideMark 1 1 (besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X))
        (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))) univ fun _ => 0 := by
  intro B
  have hg : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  set Y' := FoldedSequence.dagger Y with hY'
  set V := StepSequence.comp (FoldedSequence.dagger X) X with hV
  obtain ⟨η₁, hη₁, -, hcX⟩ := P.exists_isFrameNormal_coevBall X
  obtain ⟨ξ₁, hξ₁, hξ₄, hm₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [(StepSequence.nil (G := FoldedLabel) (f := g)), V]
  obtain ⟨ξ₂, hξ₂, -, hm₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [StepSequence.comp (StepSequence.nil (G := FoldedLabel) (f := g)) Y, StepSequence.comp V Y]
  obtain ⟨ξ₃, hξ₃, -, hm₃⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Y']
  obtain ⟨ξ', hξ', -, hm'⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Y]
  obtain ⟨η, hη, hη₄, l₁, l₄, l₅, l₆, l'⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η ≤ η₁ ∧ η ≤ ξ₁ ∧
      η ≤ ξ₂ ∧ η ≤ ξ₃ ∧ η ≤ ξ' :=
    ⟨min η₁ (min ξ₁ (min ξ₂ (min ξ₃ ξ'))),
      lt_min hη₁ (lt_min hξ₁ (lt_min hξ₂ (lt_min hξ₃ hξ'))),
      ((min_le_right _ _).trans (min_le_left _ _)).trans hξ₄,
      by simp, by simp, by simp, by simp, by simp⟩
  have hYη := hm' η l' Y (by simp)
  obtain ⟨τ₁, Fi, hτ₁, hFi, hin⟩ := P.toPresentation.exists_isFrameNormal_hcompBalls hg hη hη₄
    (hm₁ η l₄ _ (by simp)) (hm₁ η l₄ V (by simp)) hYη hYη (coevMark_clamp X)
    (productMark_boxClamp Y) (fun F hF hFη => hcX η hη l₁ F hF hFη fun _ => 0)
    (fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hg Y hη hη₄ hYη hF hFη fun _ => 0)
  have hY'η := hm₃ η l₆ Y' (by simp)
  have hNY := hm₂ η l₅ (StepSequence.comp (StepSequence.nil (G := FoldedLabel) (f := g)) Y)
    (by simp)
  have hVY := hm₂ η l₅ (StepSequence.comp V Y) (by simp)
  have hclamp : ∀ r, besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X)
      (boxClamp 0 ![1, 3, 1] r) =
        besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X) r := fun r =>
    besideMark_boxClamp (productMark_boxClamp Y) (coevMark_clamp X) r
  have hout := P.toPresentation.isFramedNormal_hcompBalls_columns hg hη hη₄ hY'η hY'η
    hNY hVY (n := 1) (Γv := besideMark 1 0 (productMark FoldedLabel.glyph Y) (coevMark X))
    (productMark_boxClamp Y')
    (fun r => by
      rw [show (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] by norm_num]
      exact hclamp r)
    (fun F hF hFη => P.toPresentation.isFrameNormal_idBall_margin hg Y' hη hη₄ hY'η hF hFη
      fun _ => 0)
    hτ₁ hFi (by
      rw [show (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] by norm_num]
      exact hin)
  exact hout

/-- The valley of a composite is the valley of the second diagram under that of the first between
two strips. -/
theorem DualPresentation.coevBall_comp {a b : A.data.D3} {f g h : SurfaceWord A.data a b}
    (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    let B := P.dualGrayBordisms
    ∀ (e : B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y) = B.comp₂ (B.dagger Y) Y)
      (e' : B.sphere (B.id₂ h) (B.comp₂ (B.dagger (B.comp₂ X Y)) (B.comp₂ X Y)) =
        B.sphere (B.id₂ h) (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y))),
      B.coevBall (B.comp₂ X Y) ≫ eqToHom e' = B.vcompBalls (B.coevBall Y)
        (B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y)) := by
  intro B e e'
  have hg : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  set C : FoldedSequence f h := StepSequence.comp X Y with hC
  set Y' := FoldedSequence.dagger Y with hY'
  set V := StepSequence.comp (FoldedSequence.dagger X) X with hV
  set W₁ := StepSequence.comp Y' (StepSequence.comp V Y) with hW₁
  have hseq : StepSequence.comp (FoldedSequence.dagger C) C = W₁ := by
    rw [hC, FoldedSequence.dagger_comp]
    simp only [hW₁, hV, hY', StepSequence.comp_assoc]
  have hcast : B.coevBall (B.comp₂ X Y) ≫ eqToHom e' =
      P.toPresentation.grayBordisms.castBall rfl hseq (P.coevBall C).toHom := rfl
  rw [hcast]
  -- margins and times
  obtain ⟨ξ, hξ, hξ₄, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X]
  obtain ⟨ξ', hξ', -, hm'⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Y]
  obtain ⟨θ, hθ₀, hθ, hθX, hθY⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ θ ≤ ξ ∧ θ ≤ ξ' :=
    ⟨min ξ ξ', lt_min hξ hξ', (min_le_left _ _).trans hξ₄, min_le_left _ _, min_le_right _ _⟩
  have hXθ := hm θ hθX X (by simp)
  have hYθ := hm' θ hθY Y (by simp)
  obtain ⟨ε, hε, hεθ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ θ / 3 := ⟨θ / 3, by linarith, le_rfl⟩
  obtain ⟨V₀, V1, V2, V3, V4, hdrawV, -⟩ :=
    StepSequence.exists_columnTime FoldedLabel.glyph X Y
  obtain ⟨τ, hτp, hτ, hτs, h0, h1, hlow, hτθ⟩ := exists_squeezedTime hθ₀ hθ V1 V2 V3 V4
  have hdraw : ∀ x y, C.drawing FoldedLabel.glyph x y =
      StepSequence.columns FoldedLabel.glyph X Y x (τ y) := fun x y =>
    (hdrawV x y).trans (columns_congr hXθ hYθ hθ₀ hθ (hτθ y).1.symm (hτθ y).2.symm)
  obtain ⟨r₀, hr₀, hr₀θ⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ τ (2 * r₀) ≤ θ := by
    obtain ⟨r, hr⟩ := hτs θ
    have : 0 < r := hτ.lt_iff_lt.1 (by rw [h0, hr]; exact hθ₀)
    exact ⟨r / 2, by linarith, le_of_eq (by rw [mul_div_cancel₀ r two_ne_zero, hr])⟩
  obtain ⟨η₂, hη₂, -, hcY⟩ := P.exists_isFrameNormal_coevBall Y
  obtain ⟨η₃, hη₃, -, hcC⟩ := P.exists_isFrameNormal_coevBall C
  obtain ⟨ξ₄, hξ₄', -, hm₄⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [(StepSequence.nil (G := FoldedLabel) (f := h)), StepSequence.comp Y' Y, W₁]
  obtain ⟨η, hη, hηθ, hητ, l₂, l₃, l₇⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ θ / 2 ∧
      τ (2 * η) ≤ θ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ ξ₄ := by
    set m := min (θ / 2) (min r₀ (min η₂ (min η₃ ξ₄))) with hmdef
    have hm0 : m ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨m, by simp only [hmdef, lt_min_iff]; exact ⟨by linarith, hr₀, hη₂, hη₃, hξ₄'⟩,
      min_le_left _ _, (hτ.monotone (by linarith)).trans hr₀θ, ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hmdef, min_le_iff, le_refl, true_or, or_true]
  have hη₄ : η ≤ 1 / 4 := by linarith
  obtain ⟨width, across, behind, front, lowLevel, highLevel⟩ :=
    nestMark_properties (ε := ε) hXθ hYθ hθ₀ hθ hε hεθ
  set Γ := nestMark ε X Y with hΓ
  obtain ⟨F₁, hF₁, hF₁η⟩ := exists_marginFrame hη hη₄
  have hu := isFramedNormal_nest_low (X := X) hθ hε hεθ ⟨F₁, hcY η hη l₂ F₁ hF₁ hF₁η fun _ => 0⟩
  have hv := isFramedNormal_nest_high (ε := ε)
    (P.toPresentation.isFramedNormal_castBall e rfl (P.isFramedNormal_insideBalls X Y))
  -- the stack
  obtain ⟨pa, mono, surj, ends, near, tlow, thigh⟩ :=
    nestCoord_properties hτp hτ h0 h1 hlow hε hη hη₄
  have e5 : 2 * ((2 : ℕ) : ℝ) + 1 = 5 := by norm_num
  obtain ⟨bottom, middle, top₀, side⟩ :=
    nestMark_readings hXθ hYθ hθ₀ hθ hε hεθ hτp hτ h0 h1 hlow hη hηθ hητ hdraw
  have top : ∀ x y Z, 7 / 2 ≤ Z → Γ ![x, nestCoord ε η τ (y, Z), Z] =
      W₁.drawing FoldedLabel.glyph x y := fun x y Z hZ => by rw [← hseq]; exact top₀ x y Z hZ
  have hh₀ := hm₄ η l₇ (StepSequence.nil (G := FoldedLabel) (f := h)) (by simp)
  have hW := hm₄ η l₇ (StepSequence.comp Y' Y) (by simp)
  obtain ⟨δ, hn, hb⟩ := P.toPresentation.exists_isNormal_stack hg
    (X₀ := (StepSequence.nil : FoldedSequence h h)) (W := StepSequence.comp Y' Y) (X₁ := W₁)
    (u := (P.coevBall Y).toHom)
    (v := B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y)) (n := 2) (Γ := Γ)
    (t := nestCoord ε η τ) hη hη₄ hh₀ hW (hm₄ η l₇ W₁ (by simp)) hu hv
    (fun x v Z => by rw [e5]; exact width x v Z)
    (across η (by linarith)) behind front lowLevel highLevel pa mono surj
    (fun Z => (ends Z).1) (fun Z => (ends Z).2) (fun Z => (near Z).1)
    (fun Z => e5.le.trans (near Z).2) (fun y Z Z' hZ => by
      rcases hZ with ⟨h, h'⟩ | ⟨⟨-, h⟩, -, h'⟩ | ⟨h, h'⟩
      · rw [tlow y Z (by linarith), tlow y Z' (by linarith)]
      · rw [tlow y Z h, tlow y Z' h']
      · rw [thigh y Z h, thigh y Z' h'])
    bottom middle top side
  -- the stack along a frame
  have ha := isLineCoord_cellCoord hη hη₄
  have hb' : IsLineCoord (7 / 2) fun z : ℝ => 5 * z - 3 / 4 :=
    { pa := (IsPiecewiseAffine.id.const_mul (5 : ℝ)).sub (IsPiecewiseAffine.const _)
      mono := fun x y hxy => by simp only; linarith
      surj := fun y => ⟨(y + 3 / 4) / 5, by simp only; ring⟩
      zero_lt := by norm_num
      lt_one := by norm_num }
  have pa' : IsPiecewiseAffine fun p : ℝ × ℝ => nestCoord ε η τ (p.1, 5 * p.2 - 3 / 4) :=
    pa.comp (IsPiecewiseAffine.fst.prodMk (hb'.pa.comp IsPiecewiseAffine.snd))
  obtain ⟨F, hF, hFq⟩ := exists_cellFrame (W := 5) (c₀ := -3 / 2) (c₁ := 13 / 2)
    (t := fun p => nestCoord ε η τ (p.1, 5 * p.2 - 3 / 4))
    one_pos (by norm_num) (by norm_num) ha hb' pa'
    (fun z => mono (5 * z - 3 / 4)) (fun z => surj (5 * z - 3 / 4))
    (fun z => (ends (5 * z - 3 / 4)).1) (fun z => (ends (5 * z - 3 / 4)).2)
    (by norm_num) (by norm_num)
  have hFΓ : (fun q => Γ (F q)) =
      fun q => Γ ![q 0, nestCoord ε η τ (q 1, 5 * q 2 - 3 / 4), 5 * q 2 - 3 / 4] :=
    funext fun q => by
      rw [hFq]
      exact across η (by linarith) _ _ _ _ (marginClamp_cellCoord hη.le hη₄ _)
  have hrhs : IsFramedNormal (B.vcompBalls (B.coevBall Y)
      (B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y)))
      (fun x => ((P.sphereChart .nil W₁).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph .nil W₁) 0 ![1, 5, 7 / 2] Γ univ fun _ => 0 := by
    refine ⟨F, hF, ⟨δ, ?_⟩, ?_⟩
    · rw [hFΓ]
      simp only [mem_univ, and_true]
      refine Eq.mp (congrArg (fun π => IsNormal _ δ _ _ _ π) ?_) hn
      exact funext fun x => isEmpty_empty.elim x
    · rw [hFΓ]
      exact hb
  exact IsFramedNormal.unique (P.toPresentation.isFramedNormal_castBall rfl hseq
    (isFramedNormal_nest_of_valley hXθ hYθ hθ₀ hθ hε hεθ hτp hτ h0 h1 hlow hη hηθ hητ hdraw
      ⟨F₁, hcC η hη l₃ F₁ hF₁ hF₁η fun _ => 0⟩ hτs)) hrhs
    (nestMark_boxClamp hXθ hYθ hθ₀ hθ hε hεθ)
    (fun r hr => absurd (mem_univ r) hr) fun x => isEmpty_empty.elim x

end DefectTQFT

end
