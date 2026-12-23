import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare
import Canon.Lemmas.DefectTQFT.Gray.Lanes.BoxFrame
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.ZorroDrawing

/-!
# Bands of whiskered sequences

A product with straight surfaces has charts with a prescribed middle coordinate, as long as it
does not change the shares of the steps. Two lanes and straight surfaces beside them are two
lanes, one of which is a whiskered sequence: only the height has to be read again in the bands.

## Main results

* `DefectTQFT.exists_middle`, `DefectTQFT.stepShare_eq_of_eqOn_middle`.
* `DefectTQFT.exists_isBoxChart_nilRight`, `DefectTQFT.exists_isBoxChart_nilLeft`.
* `DefectTQFT.threeBands`, `DefectTQFT.threeBands_right`, `DefectTQFT.threeBands_left`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- A middle coordinate which, away from the two ends, runs through the half of shift `e` as the
given coordinate does. -/
theorem exists_middle {κ e : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (he : e ∈ Icc (0 : ℝ) 1) :
    ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧ (∀ y ≤ 0, V y = y) ∧
      (∀ y, 1 ≤ y → V y = y + 1) ∧ ∀ y ∈ Icc κ (1 - κ), innerCoord (V y - e) = y := by
  obtain ⟨he0, he1⟩ := he
  set K : ℝ := 2 / κ
  have hK : 8 ≤ K := by rw [le_div_iff₀ hκ]; linarith
  have hKκ : K * κ = 2 := div_mul_cancel₀ _ hκ.ne'
  set L : ℝ → ℝ := fun y => (y + 1 / 2) / 2 + e with hL
  set F₁ : ℝ → ℝ := fun y => max y (min (K * y) (L y)) with hF₁
  set F₂ : ℝ → ℝ := fun y => min (y + 1) (max (L y) (y + 1 - K * (1 - y))) with hF₂
  have m₁ : StrictMono F₁ := fun y y' h => max_lt_max h (min_lt_min (by nlinarith)
    (by simp only [hL]; linarith))
  have m₂ : StrictMono F₂ := fun y y' h => min_lt_min (by linarith)
    (max_lt_max (by simp only [hL]; linarith) (by nlinarith))
  have c : ∀ r : ℝ, IsPiecewiseAffine fun _ : ℝ => r := fun r => IsPiecewiseAffine.const r
  have pL : IsPiecewiseAffine L := by
    simp only [hL, div_eq_mul_inv]
    exact (((IsPiecewiseAffine.id).add (c _)).mul_const _).add (c _)
  have p₁ : IsPiecewiseAffine F₁ :=
    IsPiecewiseAffine.id.max ((IsPiecewiseAffine.id.const_mul K).min pL)
  have p₂ : IsPiecewiseAffine F₂ := (IsPiecewiseAffine.id.add (c 1)).min
    (pL.max ((IsPiecewiseAffine.id.add (c 1)).sub (((c 1).sub IsPiecewiseAffine.id).const_mul K)))
  have e₁ : F₁ (1 / 2) = 1 / 2 + e := by simp only [hF₁, hL]; grind
  have e₂ : F₂ (1 / 2) = 1 / 2 + e := by simp only [hF₂, hL]; grind
  refine ⟨fun y => F₁ (min y (1 / 2)) + F₂ (max y (1 / 2)) - (1 / 2 + e),
    ((p₁.comp (IsPiecewiseAffine.id.min (c _))).add
      (p₂.comp (IsPiecewiseAffine.id.max (c _)))).sub (c _),
    fun y y' h => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rcases lt_or_ge y (1 / 2) with h' | h'
    · have h₁ := m₁ (show min y (1 / 2) < min y' (1 / 2) by grind)
      have h₂ := m₂.monotone (max_le_max h.le (le_refl (1 / 2 : ℝ)))
      simp only
      linarith
    · have h₁ := m₁.monotone (min_le_min h.le (le_refl (1 / 2 : ℝ)))
      have h₂ := m₂ (show max y (1 / 2) < max y' (1 / 2) by grind)
      simp only
      linarith
  · show F₁ (min y (1 / 2)) + F₂ (max y (1 / 2)) - (1 / 2 + e) = y
    rw [min_eq_left (by linarith), max_eq_right (by linarith), e₂, add_sub_cancel_right]
    exact max_eq_left ((min_le_left _ _).trans (by nlinarith))
  · show F₁ (min y (1 / 2)) + F₂ (max y (1 / 2)) - (1 / 2 + e) = y + 1
    rw [min_eq_right (by linarith), max_eq_left (by linarith), e₁, add_sub_cancel_left]
    exact min_eq_left ((show y + 1 ≤ y + 1 - K * (1 - y) by nlinarith).trans (le_max_right _ _))
  · obtain ⟨h₁, h₂⟩ := hy
    have hk : 2 ≤ K * y := by nlinarith
    have hk' : 2 ≤ K * (1 - y) := by nlinarith
    simp only [innerCoord, hF₁, hF₂, hL] at e₁ e₂ ⊢
    rcases le_total y (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, e₂]
      grind
    · rw [min_eq_right h, max_eq_left h, e₁]
      grind

/-- A monotone coordinate that is the given one away from the two ends keeps the shares. -/
theorem stepShare_eq_of_eqOn_middle {n : ℕ} {κ : ℝ} (hn : κ * n ≤ 1 / 4) (hκ : κ ≤ 1 / 2)
    {w : ℝ → ℝ} (hw : Monotone w) (he : ∀ y ∈ Icc κ (1 - κ), w y = y) (y : ℝ) :
    stepShare n ((1 - w y) * n) = stepShare n ((1 - y) * n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases le_total y κ with h | h
  · have := (hw h).trans_eq (he κ ⟨le_rfl, by linarith⟩)
    rw [stepShare_of_ge (show (n : ℝ) - 1 / 4 ≤ (1 - w y) * n by nlinarith),
      stepShare_of_ge (show (n : ℝ) - 1 / 4 ≤ (1 - y) * n by nlinarith)]
  rcases le_total (1 - κ) y with h' | h'
  · have := (he (1 - κ) ⟨by linarith, le_rfl⟩).symm.trans_le (hw h')
    rw [stepShare_of_le _ (show (1 - w y) * n ≤ 1 / 4 by nlinarith),
      stepShare_of_le _ (show (1 - y) * n ≤ 1 / 4 by nlinarith)]
  rw [he y ⟨h, h'⟩]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {B : Bands}

/-- A product with straight surfaces at the back has a chart with each middle coordinate that
keeps the shares. -/
theorem exists_isBoxChart_nilRight (hB : IsBlockBands B) (X : StepSequence G f f')
    (k : SurfaceWord A.data b c) {V : ℝ → ℝ} (hV : IsPiecewiseAffine V) (hm : StrictMono V)
    (h0 : ∀ y ≤ 0, V y = y) (h1 : ∀ y, 1 ≤ y → V y = y + 1)
    (hsh : ∀ y, stepShare X.gens.length ((1 - innerCoord (V y - 1)) * X.gens.length) =
      stepShare X.gens.length ((1 - y) * X.gens.length)) :
    ∃ S, IsBoxChart glyph B X (.nil : StepSequence G k k) V S := by
  obtain ⟨S, s1, s2, s3, s4, s5, s6, sn, hd⟩ := StepSequence.exists_whiskerRight_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ k (fun n => B.isSplit n _) X
  rw [hB.lo_eq] at s3
  rw [hB.hi_eq] at s4
  set n : ℝ := (X.gens.length : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have pt : IsPiecewiseAffine fun v : ℝ => (1 - innerCoord (v - 1)) * n :=
    ((IsPiecewiseAffine.const 1).sub (((IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _)
      ).const_mul 2).sub (IsPiecewiseAffine.const _))).mul_const _
  refine ⟨fun z => S (z.1, (1 - innerCoord (z.2 - 1)) * n),
    ⟨hV, hm, h0, h1, s1.comp (IsPiecewiseAffine.fst.prodMk (pt.comp IsPiecewiseAffine.snd)),
      fun v => s2 ((1 - innerCoord (v - 1)) * n), fun v x hx => by rw [s3 _ x hx]; ring,
      fun v x hx => by rw [s4 _ x hx]; ring, fun v hv x => s6 _ ?_ x, fun v hv x => s5 _ ?_ x,
      fun x y w => ?_⟩⟩
  · simp only [innerCoord]
    nlinarith
  · simp only [innerCoord]
    nlinarith
  have e := (X.whiskerRight k).drawingAt_congr_share glyph
    (s := (1 - y) * n)
    (t := (1 - innerCoord (V y - 1)) * n) (by rw [sn]; exact (hsh y).symm) x
  show (X.whiskerRight k).drawingAt glyph ((1 - y) * (X.whiskerRight k).gens.length) x = _
  rw [sn, e, hd, hB.mid_eq, hB.c₁_eq, hB.w₁_eq, hB.c₂_eq, hB.w₂_eq, div_one, div_one, sub_zero]
  simp only [laneMark_succ, laneMark_zero, diagramCell, Nat.cast_zero, mul_zero, zero_add,
    one_ne_zero, if_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
    StepSequence.drawing, hn]
  rfl

/-- A product with straight surfaces in front has a chart with each middle coordinate that keeps
the shares. -/
theorem exists_isBoxChart_nilLeft (hB : IsBlockBands B) (k : SurfaceWord A.data a b)
    (Y : StepSequence G g g') {V : ℝ → ℝ} (hV : IsPiecewiseAffine V) (hm : StrictMono V)
    (h0 : ∀ y ≤ 0, V y = y) (h1 : ∀ y, 1 ≤ y → V y = y + 1)
    (hsh : ∀ y, stepShare Y.gens.length ((1 - innerCoord (V y)) * Y.gens.length) =
      stepShare Y.gens.length ((1 - y) * Y.gens.length)) :
    ∃ S, IsBoxChart glyph B (.nil : StepSequence G k k) Y V S := by
  obtain ⟨S, s1, s2, s3, s4, s5, s6, sn, hd⟩ := StepSequence.exists_whiskerLeft_straightening glyph
    B.lo_le B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ k (fun n => B.isSplit _ n) Y
  rw [hB.lo_eq] at s3
  rw [hB.hi_eq] at s4
  set n : ℝ := (Y.gens.length : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have pt : IsPiecewiseAffine fun v : ℝ => (1 - innerCoord v) * n :=
    ((IsPiecewiseAffine.const 1).sub
      ((IsPiecewiseAffine.id.const_mul 2).sub (IsPiecewiseAffine.const _))).mul_const _
  refine ⟨fun z => S (z.1, (1 - innerCoord z.2) * n),
    ⟨hV, hm, h0, h1, s1.comp (IsPiecewiseAffine.fst.prodMk (pt.comp IsPiecewiseAffine.snd)),
      fun v => s2 ((1 - innerCoord v) * n), fun v x hx => by rw [s3 _ x hx]; ring,
      fun v x hx => by rw [s4 _ x hx]; ring, fun v hv x => s6 _ ?_ x, fun v hv x => s5 _ ?_ x,
      fun x y w => ?_⟩⟩
  · simp only [innerCoord]
    nlinarith
  · simp only [innerCoord]
    nlinarith
  have e := (Y.whiskerLeft k).drawingAt_congr_share glyph
    (s := (1 - y) * n)
    (t := (1 - innerCoord (V y)) * n) (by rw [sn]; exact (hsh y).symm) x
  refine (congrArg (fun Z : StepSequence G (k.comp g) (k.comp g') => Z.drawing glyph x y)
    (StepSequence.nil_box k Y)).trans ?_
  show (Y.whiskerLeft k).drawingAt glyph ((1 - y) * (Y.whiskerLeft k).gens.length) x = _
  rw [sn, e, hd, hB.mid_eq, hB.c₁_eq, hB.w₁_eq, hB.c₂_eq, hB.w₂_eq, div_one, div_one, sub_zero]
  simp only [laneMark_succ, laneMark_zero, diagramCell, Nat.cast_zero, mul_zero, zero_add,
    one_ne_zero, if_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    StepSequence.drawing, hn]
  rfl

variable {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- Two lanes at height `u` above a band at height `r` are two lanes, the lower of which has the
back sequence above that band: at a height read in the bands of this one. -/
theorem threeBands {κ N : ℝ → Mark D.Label} {S : ℝ → ℝ} (hS : StrictMono S)
    (hS1 : ∀ x, 1 ≤ x → S x = x + 5 / 2) {t₀ t₁ : ℝ}
    (hd : ∀ x, N x = if 3 / 2 ≤ S x then Y.drawingAt glyph t₀ (S x - 2) else κ (S x))
    {r u Z x : ℝ} (hlo : r < 3 / 2 → Z = r)
    (hhi : 3 / 2 ≤ r → (0 ≤ u → Z = u + 2) ∧ (u < 0 → Z ∈ Icc (3 / 2 : ℝ) 2)) (hx : S x = Z) :
    (if 3 / 2 ≤ r then (if 3 / 2 ≤ u then X.drawingAt glyph t₁ (u - 2)
        else Y.drawingAt glyph t₀ u) else κ r) =
      if 3 / 2 ≤ x + ramp 3 4 Z / 2 then X.drawingAt glyph t₁ (x + ramp 3 4 Z / 2 - 2)
        else N (x + ramp 3 4 Z / 2) := by
  have h₁ : S 1 = 7 / 2 := by rw [hS1 1 le_rfl]; norm_num
  have small : Z < 7 / 2 → x < 1 := fun h => hS.lt_iff_lt.1 (by linarith [hx, h₁])
  have hR : Z ≤ 3 → ramp 3 4 Z = 0 := fun h => ramp_of_le (by norm_num) h
  have hR01 := ramp_mem 3 4 Z
  rcases lt_or_ge r (3 / 2) with hr | hr
  · obtain rfl := hlo hr
    have := small (by linarith)
    rw [if_neg (not_le.2 hr), hR (by linarith), zero_div, add_zero, if_neg (by linarith), hd,
      hx, if_neg (not_le.2 hr)]
  obtain ⟨hu0, hu1⟩ := hhi hr
  rw [if_pos hr]
  rcases lt_or_ge u 0 with hu | hu
  · obtain ⟨hZ, hZ'⟩ := hu1 hu
    have := small (by linarith)
    rw [if_neg (by linarith), hR (by linarith), zero_div, add_zero, if_neg (by linarith), hd,
      if_pos (by linarith), (Y.drawingAt_outside glyph _ _).2 hu.le,
      (Y.drawingAt_outside glyph _ _).2 (by linarith)]
  have hZ := hu0 hu
  rcases lt_or_ge u (3 / 2) with hu' | hu'
  · have := small (by linarith)
    rw [if_neg (not_le.2 hu')]
    rcases le_or_gt u 1 with h | h
    · rw [hR (by linarith), zero_div, add_zero, if_neg (by linarith), hd, if_pos (by linarith),
        hx, hZ, add_sub_cancel_right]
    · have hlt : ramp 3 4 Z ≤ 1 / 2 :=
        (monotone_ramp (by norm_num) (show Z ≤ 7 / 2 by linarith)).trans_eq
          (by rw [ramp_of_mem (by norm_num) (by norm_num) (by norm_num)]; norm_num)
      have hge := hS.monotone (show x ≤ x + ramp 3 4 Z / 2 by linarith [hR01.1])
      rw [if_neg (by linarith), hd, if_pos (by linarith),
        (Y.drawingAt_outside glyph _ _).1 h.le, (Y.drawingAt_outside glyph _ _).1 (by linarith)]
  rw [if_pos hu']
  have hx1 : 1 ≤ x := hS.le_iff_le.1 (by linarith [h₁, hx])
  have hxe := (hS1 x hx1).symm.trans hx
  rcases le_or_gt 2 u with h | h
  · rw [ramp_of_ge (by norm_num) (by linarith), if_pos (by linarith)]
    congr 1
    linarith
  · have hge : 1 / 2 ≤ ramp 3 4 Z := le_of_eq_of_le
      (by rw [ramp_of_mem (by norm_num) (by norm_num) (by norm_num)]; norm_num)
      (monotone_ramp (by norm_num) (show (7 / 2 : ℝ) ≤ Z by linarith))
    have hle : ramp 3 4 Z ≤ 1 := hR01.2
    rw [(X.drawingAt_outside glyph _ _).2 (by linarith)]
    split_ifs
    · rw [(X.drawingAt_outside glyph _ _).2 (by linarith)]
    · rw [hd, if_pos (by linarith [hS.monotone (show x ≤ x + ramp 3 4 Z / 2 by linarith)]),
        (Y.drawingAt_outside glyph _ _).1
          (by linarith [hS.monotone (show x ≤ x + ramp 3 4 Z / 2 by linarith)])]

/-- Two lanes at height `u` in front of surfaces at height `r` are the lanes of the front sequence
and of the back one whiskered: at a height read in the bands of this one. -/
theorem threeBands_right {k : SurfaceWord A.data c d} {S : ℝ → ℝ} (hS : StrictMono S)
    (hS1 : ∀ x, 1 ≤ x → S x = x + 5 / 2) {t₀ t₁ : ℝ}
    (hd : ∀ x, (Y.box (.nil (f := k))).drawingAt glyph t₀ x =
      if 3 / 2 ≤ S x then Y.drawingAt glyph t₀ (S x - 2) else k.drawing (S x))
    {r u Z x : ℝ} (hlo : r < 3 / 2 → Z = r)
    (hhi : 3 / 2 ≤ r → (0 ≤ u → Z = u + 2) ∧ (u < 0 → Z ∈ Icc (3 / 2 : ℝ) 2)) (hx : S x = Z) :
    (if 3 / 2 ≤ r then (if 3 / 2 ≤ u then X.drawingAt glyph t₁ (u - 2)
        else Y.drawingAt glyph t₀ u) else k.drawing r) =
      if 3 / 2 ≤ x + ramp 3 4 Z / 2 then X.drawingAt glyph t₁ (x + ramp 3 4 Z / 2 - 2)
        else (Y.box (.nil (f := k))).drawingAt glyph t₀ (x + ramp 3 4 Z / 2) :=
  threeBands glyph hS hS1 hd hlo hhi hx

/-- Two lanes at height `u` behind surfaces at height `r` are the lanes of the front sequence
whiskered and of the back one: at a height read in the bands of the first. -/
theorem threeBands_left {k : SurfaceWord A.data d a} {S : ℝ → ℝ} (hS : StrictMono S)
    (hS0 : ∀ x ≤ 0, S x = x - 1 / 2) {t₀ t₁ : ℝ}
    (hd : ∀ x, (StepSequence.box (.nil (f := k)) X).drawingAt glyph t₁ x =
      if 3 / 2 ≤ S x then k.drawing (S x - 2) else X.drawingAt glyph t₁ (S x))
    {r u Z x : ℝ} (hhi : 3 / 2 ≤ r → Z = r)
    (hlo : r < 3 / 2 → (u ≤ 3 → Z = u - 2) ∧ (3 < u → Z ∈ Icc (1 : ℝ) (3 / 2))) (hx : S x = Z) :
    (if 3 / 2 ≤ r then k.drawing (r - 2)
        else if 3 / 2 ≤ u then X.drawingAt glyph t₁ (u - 2) else Y.drawingAt glyph t₀ u) =
      if 3 / 2 ≤ 2 + x - (1 - ramp (-1) 0 Z) / 2
        then (StepSequence.box (.nil (f := k)) X).drawingAt glyph t₁
          (2 + x - (1 - ramp (-1) 0 Z) / 2 - 2)
        else Y.drawingAt glyph t₀ (2 + x - (1 - ramp (-1) 0 Z) / 2) := by
  have h₀ : S 0 = -(1 / 2) := by rw [hS0 0 le_rfl]; norm_num
  have large : -(1 / 2) ≤ Z → 0 ≤ x := fun h => hS.le_iff_le.1 (by linarith [hx, h₀])
  have hR : 0 ≤ Z → ramp (-1) 0 Z = 1 := fun h => ramp_of_ge (by norm_num) h
  have hR01 := ramp_mem (-1) 0 Z
  rcases le_or_gt (3 / 2) r with hr | hr
  · obtain rfl := hhi hr
    have := large (by linarith)
    rw [if_pos hr, hR (by linarith), sub_self, zero_div, sub_zero, if_pos (by linarith),
      add_sub_cancel_left, hd, hx, if_pos hr]
  obtain ⟨hu0, hu1⟩ := hlo hr
  rw [if_neg (not_le.2 hr)]
  rcases lt_or_ge 3 u with hu | hu
  · obtain ⟨hZ, hZ'⟩ := hu1 hu
    have := large (by linarith)
    rw [if_pos (by linarith), hR (by linarith), sub_self, zero_div, sub_zero,
      if_pos (by linarith), add_sub_cancel_left, hd,
      (X.drawingAt_outside glyph _ _).1 (by linarith)]
    split_ifs
    · rw [(k.drawing_outside _).2 (by linarith)]
    · rw [(X.drawingAt_outside glyph _ _).1 (by linarith)]
  have hZ := hu0 hu
  rcases lt_or_ge u (3 / 2) with hu' | hu'
  · rw [if_neg (not_le.2 hu')]
    have hx0 : x ≤ 0 := (hS.le_iff_le (b := (0 : ℝ))).1 (by linarith)
    have hxe := (hS0 x hx0).symm.trans hx
    rcases le_or_gt u 1 with h | h
    · rw [ramp_of_le (by norm_num) (by linarith), if_neg (by linarith)]
      congr 1
      linarith
    · rw [(Y.drawingAt_outside glyph _ _).1 h.le]
      split_ifs
      · rw [hd, hS0 _ (by linarith [hR01.2]), if_neg (by linarith [hR01.2]),
          (X.drawingAt_outside glyph _ _).2 (by linarith [hR01.2])]
      · rw [(Y.drawingAt_outside glyph _ _).1 (by linarith [hR01.1])]
  rw [if_pos hu']
  have hx0 := large (by linarith)
  have hge : 1 / 2 ≤ ramp (-1) 0 Z := le_of_eq_of_le
    (by rw [ramp_of_mem (by norm_num) (by norm_num) (by norm_num)]; norm_num)
    (monotone_ramp (by norm_num) (show (-(1 / 2) : ℝ) ≤ Z by linarith))
  rw [if_pos (show 3 / 2 ≤ 2 + x - (1 - ramp (-1) 0 Z) / 2 by linarith), hd]
  rcases le_or_gt 2 u with h | h
  · rw [hR (by linarith), sub_self, zero_div, sub_zero, add_sub_cancel_left, hx]
    split_ifs
    · linarith
    · rw [hZ]
  · have hle := hS.monotone
      (show 2 + x - (1 - ramp (-1) 0 Z) / 2 - 2 ≤ x by linarith [hR01.2])
    rw [if_neg (by linarith), (X.drawingAt_outside glyph _ _).2 (by linarith),
      (X.drawingAt_outside glyph _ _).2 (by linarith)]

end DefectTQFT

end
