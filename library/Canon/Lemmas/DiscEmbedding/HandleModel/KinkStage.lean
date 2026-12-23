/-
The twisted stage and the lower child in the coordinates of the box and the band.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkBand
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkPieces

/-!
# The twisted stage in the box and the band

A point of the lower strip has the phase of its place round the hole and its coordinate across;
a point of the upper strip off the square has a place along the band and one across.  The lower
strip goes to the box and the lower child to the bay, turned back by the twist, so that they agree
where the twisted stage meets the child.

## Main definitions

* `DiscEmbedding.StageHandle.boxStage`, `DiscEmbedding.StageHandle.boxBase`: the two maps into
  the box.
* `DiscEmbedding.StageHandle.bandCoord`: the coordinates on the band.

## Main results

* `DiscEmbedding.StageHandle.boxBase_eq_boxStage`: the two maps agree.
* `DiscEmbedding.StageHandle.injOn_boxStage`, `DiscEmbedding.StageHandle.injOn_boxBase`.
* `DiscEmbedding.StageHandle.injOn_bandCoord`: the band's coordinates determine the point.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The place of a point of the lower strip in the section of the hole below it. -/
def stripSection (p : ℝ × ℝ × ℝ) : ℂ := ⟨(move (-1) p).1, (move (-1) p).2.2 + 5 / 4⟩

/-- The phase of a point of the lower strip round the hole, `1` over the middle of the square. -/
def stripPhase (p : ℝ × ℝ × ℝ) : ℂ := -Complex.I * (‖stripSection p‖⁻¹ • stripSection p)

/-- The coordinates of a point of the upper strip along the band and across it. -/
def bandCoord (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (-3 * (-stripPhase (SaddleBlock.swap p)).arg / (Real.pi - Real.arctan 4), -Real.arctan (4 * p.1))

/-- The fibre coordinate of the square read with the sense of the twist. -/
def fibreSign (n : ℤ) (f : ℂ) : ℂ := if n = 1 then f else -conj f

/-- The coordinates of the chart at the first preimage of the double point. -/
def boxTurn (n : ℤ) (a : ℂ × ℂ) : ℂ × ℂ :=
  (conj a.1, if n = 1 then -conj a.2 else -a.2)

/-- The level in the box of a level of the strip at a height. -/
def stageLevel (Y t : ℝ) : ℝ := faceLevel Y + (1 - faceLevel Y) * (t + 1) / 2

/-- The thickened lower strip in the box. -/
def boxStage (n : ℤ) (z : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ :=
  let v := boxPoint (boxHeight z.1.2.1)
    (stageLevel (boxHeight z.1.2.1) (square z.2).1, n * (square z.2).2)
  boxTurn n (stripPhase z.1 * v.1, stripPhase z.1 * v.2)

/-- The turns of the twist left over at a phase, a loop with no winding. -/
def phaseTurns (α : ℂ) : ℝ :=
  if α.re ≤ 0 then (-α).arg / (2 * Real.pi)
  else α.arg / (2 * Real.pi) + 1 / 2 - slabRamp (-α.im / (4 * max α.re (1 / 16)))

/-- The coordinates of the lower child in the bay. -/
def childSpin (n : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (-Complex.I * z.1, Complex.I * unitPoint (‖z.1‖ * phaseTurns (-Complex.I * (‖z.1‖⁻¹ • z.1))) *
    fibreSign n (-z.2))

/-- The lower child in the box. -/
def boxBase (n : ℤ) (z : ℂ × ℂ) : ℂ × ℂ := boxTurn n (boxChild (childSpin n z))

theorem norm_fibreSign (n : ℤ) (f : ℂ) : ‖fibreSign n f‖ = ‖f‖ := by
  rw [fibreSign]
  split_ifs <;> simp

theorem fibreSign_injective (n : ℤ) : Function.Injective (fibreSign n) := fun f g h => by
  simp only [fibreSign] at h
  split_ifs at h
  · exact h
  · exact (starRingEnd ℂ).injective (neg_injective h)

theorem continuous_fibreSign (n : ℤ) : Continuous (fibreSign n) := by
  unfold fibreSign
  split_ifs <;> fun_prop

theorem boxTurn_injective (n : ℤ) : Function.Injective (boxTurn n) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext ((starRingEnd ℂ).injective h1) ?_
  simp only [boxTurn] at h2
  split_ifs at h2
  · exact (starRingEnd ℂ).injective (neg_injective h2)
  · exact neg_injective h2

theorem norm_boxTurn (n : ℤ) (a : ℂ × ℂ) :
    ‖(boxTurn n a).1‖ = ‖a.1‖ ∧ ‖(boxTurn n a).2‖ = ‖a.2‖ := by
  simp only [boxTurn]
  refine ⟨Complex.norm_conj _, ?_⟩
  split_ifs <;> simp

theorem continuous_boxTurn (n : ℤ) : Continuous (boxTurn n) := by
  unfold boxTurn
  split_ifs <;> fun_prop

/-- The square's radial map commutes with changing the sign of the second coordinate. -/
theorem fibreSign_round {n : ℤ} (hn : n = 1 ∨ n = -1) (a b : ℝ) :
    fibreSign n (round (a, b)) = round (a, n * b) := by
  rcases hn with rfl | rfl
  · simp [fibreSign]
  · rw [fibreSign, if_neg (by norm_num)]
    have hk : ∀ v : ℝ × ℝ, round v = (‖v‖ / ‖imRe.symm v‖) • imRe.symm v := fun v => rfl
    have h1 : ‖((a, ((-1 : ℤ) : ℝ) * b) : ℝ × ℝ)‖ = ‖((a, b) : ℝ × ℝ)‖ := by
      simp [Prod.norm_def]
    have h2 : imRe.symm (a, ((-1 : ℤ) : ℝ) * b) = -conj (imRe.symm (a, b)) := by
      rw [imRe_symm_apply, imRe_symm_apply]
      apply Complex.ext <;> simp
    rw [hk, hk (a, ((-1 : ℤ) : ℝ) * b), h1, h2, norm_neg, Complex.norm_conj, Complex.real_smul,
      map_mul, Complex.conj_ofReal, Complex.real_smul]
    ring

theorem fibreSign_mul {n : ℤ} (hn : n = 1 ∨ n = -1) (t : ℝ) (f : ℂ) :
    fibreSign n (unitPoint (n * t) * f) = unitPoint t * fibreSign n f := by
  rcases hn with rfl | rfl
  · simp [fibreSign]
  · simp only [fibreSign, show ((-1 : ℤ) = 1) = False by norm_num, if_false, map_mul, mul_neg,
      unitPoint_eq, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring_nf

/-! ### Phases -/

theorem sectionPoint_eq_smul {c : ℂ} (hc : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ sectionPoint c = r • c :=
  ⟨_, div_pos (norm_pos_iff.2 hc) (isGauge_sectionGauge.pos c hc), rfl⟩

theorem sectionGauge_stripSection {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    sectionGauge (stripSection p) = 1 := by
  have hd := depth_move_of_stripA (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hp
  have he : holePoint (stripSection p) p.2.1 = move (-1) p := by
    refine Prod.ext rfl (Prod.ext (move_snd_fst_of_stripA _ hp).symm ?_)
    simp [holePoint, stripSection]
  rw [← he] at hd
  refine le_antisymm (depth_holePoint_le_iff.1 hd.le) ?_
  by_contra hlt
  rw [not_le] at hlt
  simp only [depth, tail, holePoint, ← max_add_add_left, add_zero] at hd
  simp only [sectionGauge, max_lt_iff] at hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |(stripSection p).im| < 1 / 4 by linarith [hlt.1])
  linarith [max_lt (max_lt (show (stripSection p).im - 5 / 4 < -1 by linarith)
    (show (stripSection p).im - 5 / 4 + (|(stripSection p).re| - 1) < -1 by linarith))
    (show -2 * ((stripSection p).im - 5 / 4) - 4 < -1 by linarith)]

theorem stripSection_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) : stripSection p ≠ 0 := fun e => by
  have h := sectionGauge_stripSection hp
  rw [e] at h
  norm_num [sectionGauge] at h

theorem norm_stripPhase {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) : ‖stripPhase p‖ = 1 := by
  rw [stripPhase, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (stripSection_ne_zero hp))]

theorem continuousOn_stripPhase : ContinuousOn stripPhase stripA := by
  have h : Continuous stripSection := by
    have e : stripSection = fun p =>
        ((move (-1) p).1 : ℂ) + (((move (-1) p).2.2 + 5 / 4 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [stripSection]
    have hm : Continuous fun p => move (-1) p :=
      continuous_move.comp (continuous_const.prodMk continuous_id)
    rw [e]
    exact (Complex.continuous_ofReal.comp hm.fst).add ((Complex.continuous_ofReal.comp
      (hm.snd.snd.add continuous_const)).mul continuous_const)
  exact continuousOn_const.mul ((h.norm.continuousOn.inv₀ fun p hp =>
    norm_ne_zero_iff.2 (stripSection_ne_zero hp)).smul h.continuousOn)

theorem eq_of_stripPhase_eq {p q : ℝ × ℝ × ℝ} (hp : p ∈ stripA) (hq : q ∈ stripA)
    (hy : p.2.1 = q.2.1) (h : stripPhase p = stripPhase q) : p = q := by
  have hwp := stripSection_ne_zero hp
  have hwq := stripSection_ne_zero hq
  have h' := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h
  have hs : stripSection p = (‖stripSection p‖ * ‖stripSection q‖⁻¹) • stripSection q := by
    rw [mul_smul, ← h', smul_inv_smul₀ (norm_ne_zero_iff.2 hwp)]
  have hg := congrArg sectionGauge hs
  rw [isGauge_sectionGauge.smul _ (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))),
    sectionGauge_stripSection hp, sectionGauge_stripSection hq, mul_one] at hg
  rw [← hg, one_smul] at hs
  refine move_injective (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) ?_
  refine Prod.ext (congrArg Complex.re hs) (Prod.ext ?_ ?_)
  · rw [move_snd_fst_of_stripA _ hp, move_snd_fst_of_stripA _ hq, hy]
  · have := congrArg Complex.im hs
    simp only [stripSection] at this
    linarith

theorem stripPhase_square {x y : ℝ} (hx : |x| ≤ 1) :
    0 < (stripPhase (x, y, 0)).re ∧ (stripPhase (x, y, 0)).arg = -Real.arctan (4 * x) := by
  have e : stripSection (x, y, 0) = (⟨x, 1 / 4⟩ : ℂ) := by
    have : (move (-1) (x, y, 0)).2.2 = (-1 : ℝ) := by simp [move]
    refine Complex.ext (bend_of_abs_le _ hx) ?_
    simp only [stripSection, this]
    norm_num
  have hα : stripPhase (x, y, 0) =
      ((‖(⟨x, 1 / 4⟩ : ℂ)‖⁻¹ : ℝ) : ℂ) * ⟨1 / 4, -x⟩ := by
    rw [stripPhase, e, Complex.real_smul]
    apply Complex.ext <;> simp
  have hn : (0 : ℝ) < ‖(⟨x, 1 / 4⟩ : ℂ)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h
    norm_num at this)
  refine ⟨by
    rw [hα]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hn (by norm_num), ?_⟩
  rw [hα, Complex.arg_real_mul _ hn]
  have hre : 0 < (⟨1 / 4, -x⟩ : ℂ).re := by norm_num
  obtain ⟨h1, h2⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  rw [← Real.arctan_tan h1 h2, Complex.tan_arg, ← Real.arctan_neg]
  congr 1
  ring

/-! ### The twist and the child -/

theorem unitPoint_arg_div (z : ℂ) (hz : ‖z‖ = 1) : unitPoint (z.arg / (2 * Real.pi)) = z := by
  rw [unitPoint_eq, show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul]

theorem unitPoint_neg_mul (a b : ℝ) : unitPoint (a - b) * unitPoint b = unitPoint a := by
  rw [unitPoint_eq, unitPoint_eq, unitPoint_eq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unitPoint_phaseTurns_right {α : ℂ} (hα : ‖α‖ = 1) (h : 0 < α.re) :
    unitPoint (phaseTurns α) * unitPoint (slabRamp (-α.im / (4 * max α.re (1 / 16)))) = -α := by
  rw [phaseTurns, if_neg (not_le.2 h), unitPoint_neg_mul, unitPoint_add_half,
    unitPoint_arg_div α hα]

/-- Where the twist does nothing, the turns left over are the half turn from the phase. -/
theorem unitPoint_phaseTurns_of_outside {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA)
    (h : ¬(|(move (-1) p).1| ≤ 1 / 2 ∧ -5 / 4 ≤ (move (-1) p).2.2)) :
    unitPoint (phaseTurns (stripPhase p)) = -stripPhase p := by
  have hα := norm_stripPhase hp
  set α := stripPhase p with hαdef
  rcases le_or_gt α.re 0 with hre | hre
  · rw [phaseTurns, if_pos hre, unitPoint_arg_div _ (by rw [norm_neg, hα])]
  · set w := stripSection p
    have hκ : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (stripSection_ne_zero hp))
    have h1 : α.re = ‖w‖⁻¹ * w.im ∧ α.im = -(‖w‖⁻¹ * w.re) := by
      simp only [hαdef, stripPhase, Complex.real_smul]
      constructor <;> simp <;> rfl
    have hw : 0 < w.im := by
      rw [h1.1] at hre
      exact pos_of_mul_pos_right hre hκ.le
    have hwm : 1 / 2 < |w.re| := by
      by_contra hle
      exact h ⟨not_lt.1 hle, by simp only [w, stripSection] at hw; linarith⟩
    have hw4 : w.im ≤ 1 / 4 := by
      have := (le_max_left _ _).trans_eq (sectionGauge_stripSection hp)
      linarith [le_abs_self w.im]
    set X := -α.im / (4 * max α.re (1 / 16)) with hX
    have hXabs : 1 / 2 ≤ |X| := by
      rw [hX, abs_div, abs_neg, abs_of_pos (a := 4 * max α.re (1 / 16))
        (by linarith [le_max_right α.re (1 / 16)]),
        le_div_iff₀ (by linarith [le_max_right α.re (1 / 16)])]
      have hsq : α.re * α.re + α.im * α.im = 1 := by
        have := Complex.sq_norm α
        rw [hα, Complex.normSq_apply] at this
        linarith
      rcases max_choice α.re (1 / 16) with e | e <;> rw [e]
      · rw [h1.1, h1.2, abs_neg, abs_mul, abs_of_pos hκ]
        nlinarith
      · have : α.re ≤ 1 / 16 := e ▸ le_max_left _ _
        nlinarith [abs_nonneg α.im, sq_abs α.im]
    have hint : ∃ k : ℤ, slabRamp X = k := by
      rcases le_abs.1 hXabs with e | e
      · exact ⟨0, by rw [slabRamp, max_eq_left (min_le_of_right_le (by linarith))]; simp⟩
      · exact ⟨1, by
          rw [slabRamp, min_eq_left (by linarith), max_eq_right zero_le_one, Int.cast_one]⟩
    obtain ⟨k, hk⟩ := hint
    have := unitPoint_phaseTurns_right hα hre
    rw [← hX, hk] at this
    rw [← this, show (k : ℝ) = 0 + (k : ℝ) by ring, unitPoint_add_int, unitPoint_eq 0]
    simp

theorem sectionPhase_of_eq {p : ℝ × ℝ × ℝ} {c : ℂ} (hp : p ∈ stripA)
    (h : stripSection p = sectionPoint c) :
    ‖c‖ = 1 ∧ -Complex.I * (‖c‖⁻¹ • c) = stripPhase p := by
  have hc : ‖c‖ = 1 := by rw [← sectionGauge_sectionPoint, ← h, sectionGauge_stripSection hp]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  obtain ⟨r, hr, e⟩ := sectionPoint_eq_smul hc0
  refine ⟨hc, ?_⟩
  rw [stripPhase, h, e, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, mul_smul, hc, inv_one,
    one_smul, one_smul, inv_smul_smul₀ hr.ne']

/-- **The twisted stage and the lower child meet where their maps into the box agree.** -/
theorem boxBase_eq_boxStage {n : ℤ} (hn : n = 1 ∨ n = -1) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1)
    (hb : ‖z.2‖ ≤ 1) {p : ℝ × ℝ × ℝ} {e : ℂ} (hp : p ∈ surface) (he : ‖e‖ ≤ 1)
    (h : childCore false z = twistedStage n (p, e)) :
    ‖z.1‖ = 1 ∧ p ∈ stripA ∧ boxBase n z = boxStage n (p, e) := by
  have hP := stagePoint_mem_offHole (z := (p, e)) hp he
  have hQ := bijOn_toHandle.injOn (childPoint_mem false hc hb) (mapsTo_twist n hP).1 h
  have hA : (twist n (stagePoint (p, e))).1 ∈ holeA := hQ ▸ childPoint_fst_mem false hc hb
  have hA' := twist_mem_holeA (-n) (mapsTo_twist n hP) hA
  rw [twist_twist _ _ hP, neg_add_cancel, twist_zero hP] at hA'
  obtain ⟨ht, hpA⟩ := (move_mem_holeA_iff (square_fst_mem he) hp).1 hA'
  set y := p.2.1
  set u := (square e).2
  have hy : |y| ≤ 1 := hpA.1
  have hu : |u| ≤ 1 := (abs_square_le he).2
  have hfix : stagePoint (p, e) = (((move (-1) p).1, y, (move (-1) p).2.2), u) := by
    simp only [stagePoint, ht]
    exact Prod.ext (Prod.ext rfl (Prod.ext (move_snd_fst_of_stripA _ hpA) rfl)) rfl
  obtain ⟨r, hr, hchild⟩ : ∃ r : ℂ, (unitPoint (phaseTurns (stripPhase p)) *
      fibreSign n r = -stripPhase p * round (y, n * u)) ∧
      twist n (stagePoint (p, e)) = (((move (-1) p).1, (square r).1, (move (-1) p).2.2),
        (square r).2) := by
    by_cases hin : |(move (-1) p).1| ≤ 1 / 2 ∧ -5 / 4 ≤ (move (-1) p).2.2
    · set x := (move (-1) p).1
      have hz : (move (-1) p).2.2 = -1 := by
        have hd := depth_move_of_stripA (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hpA
        rw [depth, tail_eq_zero (by linarith [hin.1] : |x| ≤ 1), add_zero] at hd
        rcases max_choice (move (-1) p).2.2 (-2 * (move (-1) p).2.2 - 4) with e' | e' <;>
          rw [e'] at hd <;> linarith [hin.2]
      refine ⟨unitPoint (n * slabRamp x) * round (y, u), ?_, ?_⟩
      · have hw : stripSection p = (⟨x, 1 / 4⟩ : ℂ) := by
          refine Complex.ext rfl ?_
          simp only [stripSection, hz]
          norm_num
        have hκ : 0 < ‖stripSection p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (stripSection_ne_zero hpA))
        have hα := norm_stripPhase hpA
        have h1 : (stripPhase p).re = ‖stripSection p‖⁻¹ * (1 / 4) ∧
            (stripPhase p).im = -(‖stripSection p‖⁻¹ * x) := by
          rw [stripPhase, Complex.real_smul, hw]
          constructor <;> simp
        have hn1 : ‖stripSection p‖ ≤ 1 := by
          have := Complex.norm_le_abs_re_add_abs_im (stripSection p)
          rw [hw] at this ⊢
          simp only at this
          norm_num at this
          linarith [hin.1]
        have hbig : 1 / 16 ≤ (stripPhase p).re := by
          rw [h1.1]
          nlinarith [(one_le_inv₀ (norm_pos_iff.2 (stripSection_ne_zero hpA))).2 hn1]
        have hX : -(stripPhase p).im / (4 * max (stripPhase p).re (1 / 16)) = x := by
          rw [max_eq_left hbig, h1.1, h1.2, neg_neg]
          field_simp
          rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (stripSection_ne_zero hpA))]
        have key := unitPoint_phaseTurns_right hα (by linarith)
        rw [hX] at key
        rw [fibreSign_mul hn, fibreSign_round hn, ← mul_assoc, key]
      · rw [hfix, hz, twist_face n (by linarith [hin.1]) hy hu]
    · refine ⟨round (y, u), ?_, ?_⟩
      · rw [fibreSign_round hn, unitPoint_phaseTurns_of_outside hpA hin]
      · rw [hfix, square_round, twist_of_le]
        by_contra hc'
        rw [not_or, not_lt, not_lt] at hc'
        exact hin hc'
  rw [hchild] at hQ
  simp only [childPoint, sheet, id_eq, holePoint, Prod.mk.injEq] at hQ
  obtain ⟨⟨hx', hy', hz'⟩, hu'⟩ := hQ
  have hsec : stripSection p = sectionPoint z.1 := by
    refine Complex.ext hx'.symm ?_
    simp only [stripSection]
    linarith
  obtain ⟨hc1, hph⟩ := sectionPhase_of_eq hpA hsec
  have hb' : turn false z.2 = r := by
    rw [← round_square (turn false z.2), ← round_square r, Prod.ext hy' hu']
  refine ⟨hc1, hpA, ?_⟩
  have hspin : childSpin n z =
      (stripPhase p, stripPhase p * (-Complex.I * round (y, n * u))) := by
    simp only [childSpin]
    refine Prod.ext ?_ ?_
    · show -Complex.I * z.1 = _
      rw [← hph, hc1, inv_one, one_smul]
    · show Complex.I * unitPoint _ * fibreSign n (turn false z.2) = _
      rw [hph, hc1, one_mul, hb', mul_assoc, hr]
      ring
  have hα : ‖stripPhase p‖ = 1 := norm_stripPhase hpA
  have hα0 : stripPhase p ≠ 0 := norm_ne_zero_iff.1 (by rw [hα]; exact one_ne_zero)
  have hnu : ‖((y, (n : ℝ) * u) : ℝ × ℝ)‖ ≤ 1 := by
    refine norm_pair_le hy ?_
    rcases hn with rfl | rfl <;> simpa using hu
  have hq : ‖-Complex.I * round (y, n * u)‖ ≤ 1 := by
    rwa [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_round]
  rw [boxBase, hspin, boxStage, boxChild]
  simp only [norm_mul _ (-Complex.I * _), hα, one_mul]
  rw [if_pos hq, mul_div_cancel_left₀ _ hα0, facePoint, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul, square_round]
  simp only [stageLevel, ht, show (-1 : ℝ) + 1 = 0 by norm_num, mul_zero, zero_div, add_zero]
  rfl

/-- The attaching region of the lower child lies in the twisted stage. -/
theorem exists_twistedStage_eq_childCore (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ = 1)
    (hb : ‖z.2‖ ≤ 1) :
    ∃ p ∈ surface, ∃ e : ℂ, ‖e‖ ≤ 1 ∧ twistedStage n (p, e) = childCore false z := by
  have hQ := childPoint_mem false hc.le hb
  have hA := childPoint_fst_mem false hc.le hb
  have hd : depth (childPoint false z).1 = -1 :=
    depth_holePoint_of_eq ((sectionGauge_sectionPoint _).trans hc)
  have hoff : childPoint false z ∈ offHole := by
    refine ⟨hQ, fun hx => ?_⟩
    rw [depth, tail_eq_zero hx.le, add_zero] at hd
    rcases max_choice (childPoint false z).1.2.2 (-2 * (childPoint false z).1.2.2 - 4) with e | e
      <;>
      rw [e] at hd
    · exact Or.inr hd.ge
    · exact Or.inl (by linarith)
  have hP := mapsTo_twist (-n) hoff
  obtain ⟨z', hz', hzP⟩ := mem_childCore_false_of_holeA hP.1 (twist_mem_holeA (-n) hoff hA)
  obtain ⟨hc', hb'⟩ := mem_handle_fibre hz'
  have hPz := bijOn_toHandle.injOn (childPoint_mem false hc' hb') hP.1 hzP
  have hsame : (twist (-n) (childPoint false z)).1.1 = (childPoint false z).1.1 ∧
      (twist (-n) (childPoint false z)).1.2.2 = (childPoint false z).1.2.2 := by
    by_cases hin : |(childPoint false z).1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ (childPoint false z).1.2.2
    · have hz1 : (childPoint false z).1.2.2 = -1 := by
        rw [depth, tail_eq_zero (by linarith [hin.1]), add_zero] at hd
        rcases max_choice (childPoint false z).1.2.2 (-2 * (childPoint false z).1.2.2 - 4)
          with e | e <;> rw [e] at hd <;> linarith [hin.2]
      obtain ⟨x, y, zz, u, hcp⟩ : ∃ x y zz u, childPoint false z = ((x, y, zz), u) :=
        ⟨_, _, _, _, rfl⟩
      rw [hcp] at hin hz1 hA hQ ⊢
      simp only at hin hz1
      subst hz1
      rw [twist_face (-n) (by linarith [hin.1]) (show |y| ≤ 1 from hA.1) (abs_le.2 hQ.2)]
      exact ⟨rfl, rfl⟩
    · rw [twist, if_neg hin]
      exact ⟨rfl, rfl⟩
  have hc1 : ‖z'.1‖ = 1 := by
    have h1 : sectionPoint z'.1 = sectionPoint z.1 := by
      rw [← hPz] at hsame
      simp only [childPoint, sheet, id_eq, holePoint, sub_left_inj] at hsame
      exact Complex.ext hsame.1 hsame.2
    rw [sectionPoint_injective h1, hc]
  obtain ⟨p, hp, e, he, h⟩ := exists_stageCore_eq false hc1 hb'
  refine ⟨p, hp, e, he, ?_⟩
  show toHandle (twist n (stagePoint (p, e))) = toHandle _
  rw [bijOn_toHandle.injOn (stagePoint_mem (z := (p, e)) hp he) (childPoint_mem false hc' hb') h,
    hPz, twist_twist _ _ hoff, add_neg_cancel, twist_zero hoff]

/-! ### Injectivity and bounds -/

theorem norm_childSpin (n : ℤ) (z : ℂ × ℂ) : ‖childSpin n z‖ = ‖z‖ := by
  simp [childSpin, Prod.norm_def, norm_unitPoint, norm_fibreSign]

theorem childSpin_injective (n : ℤ) : Function.Injective (childSpin n) := fun z w h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e1 : z.1 = w.1 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
  simp only [childSpin, e1] at h2
  exact Prod.ext e1 (neg_injective (fibreSign_injective n
    (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.1 (by
      rw [norm_unitPoint]; exact one_ne_zero))) h2)))

theorem injOn_boxBase (n : ℤ) : InjOn (boxBase n) (closedBall 0 1) := fun z hz w hw h =>
  childSpin_injective n (injOn_boxChild (by rwa [mem_closedBall_zero_iff, norm_childSpin,
    ← mem_closedBall_zero_iff]) (by rwa [mem_closedBall_zero_iff, norm_childSpin,
    ← mem_closedBall_zero_iff]) (boxTurn_injective n h))

theorem stageLevel_bounds {Y t : ℝ} (hY : |Y| ≤ 1) (ht : |t| ≤ 1) :
    faceLevel Y ≤ stageLevel Y t ∧ |stageLevel Y t| ≤ 1 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨k1, k2⟩ := faceLevel_mem hY
  simp only [stageLevel]
  refine ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

theorem stage_bounds {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) {e : ℂ}
    (he : ‖e‖ ≤ 1) :
    faceLevel (boxHeight p.2.1) ≤ stageLevel (boxHeight p.2.1) (square e).1 ∧
      ‖((stageLevel (boxHeight p.2.1) (square e).1, (n : ℝ) * (square e).2) : ℝ × ℝ)‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_square_le he
  obtain ⟨ha, hb⟩ := stageLevel_bounds (abs_boxHeight_le hp.1) h1
  refine ⟨ha, norm_pair_le hb ?_⟩
  rcases hn with rfl | rfl <;> simpa using h2

theorem injOn_boxStage {n : ℤ} (hn : n = 1 ∨ n = -1) :
    InjOn (boxStage n) (stripA ×ˢ closedBall 0 1) := by
  rintro ⟨p, e⟩ ⟨hp, he⟩ ⟨q, f⟩ ⟨hq, hf⟩ h
  rw [mem_closedBall_zero_iff] at he hf
  obtain ⟨hl, hv⟩ := stage_bounds hn hp he
  obtain ⟨hl', hv'⟩ := stage_bounds hn hq hf
  have h' := boxTurn_injective n h
  have ho := congrArg orbit h'
  rw [orbit_mul, orbit_mul, orbit_boxPoint hv (ne_zero_of_faceLevel_le hl),
    orbit_boxPoint hv' (ne_zero_of_faceLevel_le hl'), norm_stripPhase hp, norm_stripPhase hq,
    one_pow, one_smul, one_smul] at ho
  obtain ⟨hY, hv2⟩ := boxOrbit_inj hv ho
  simp only [Prod.mk.injEq] at hv2
  have hy := boxHeight_injective hY
  simp only at hy hv2 h'
  rw [← hv2.1, ← hv2.2, ← hy] at h'
  have hS := orbitNorm_boxOrbit_pos hv (ne_zero_of_faceLevel_le hl)
  obtain ⟨-, hα⟩ := eq_of_mul_orbitLift_eq hS hS (norm_stripPhase hp) (norm_stripPhase hq) h'
  have hpq := eq_of_stripPhase_eq hp hq hy hα
  subst hpq
  obtain ⟨e1, e2⟩ := hv2
  have hk : faceLevel (boxHeight p.2.1) ≤ 1 / 2 := by
    simp only [faceLevel]; linarith [abs_nonneg (boxHeight p.2.1)]
  have ht : (square e).1 = (square f).1 := by
    simp only [stageLevel] at e1
    nlinarith
  have hu : (square e).2 = (square f).2 := by
    rcases hn with rfl | rfl <;> simpa using e2
  rw [Prod.mk.injEq]
  exact ⟨rfl, by rw [← round_square e, ← round_square f, Prod.ext ht hu]⟩

/-- The lower strip meets the child in the box only over the attaching region of the child. -/
theorem eq_of_boxStage_eq_boxBase {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA)
    {e : ℂ} (he : ‖e‖ ≤ 1) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) (h : boxStage n (p, e) = boxBase n z) :
    ‖z.1‖ = 1 := by
  obtain ⟨hl, hv⟩ := stage_bounds hn hp he
  have h' := (eq_of_boxPoint_eq_boxChild hv hl (norm_stripPhase hp)
    ((norm_childSpin n z).trans_le hz) (boxTurn_injective n h)).1
  simpa [childSpin] using h'

theorem bandCoord_mem {p : ℝ × ℝ × ℝ} (hp : SaddleBlock.swap p ∈ outerA) :
    bandCoord p ∈ Icc (-3 : ℝ) 3 ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  set q := SaddleBlock.swap p with hq
  set α := stripPhase q with hαdef
  have hα : ‖α‖ = 1 := norm_stripPhase hp.1
  set w := stripSection q
  have hκ : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (stripSection_ne_zero hp.1))
  have h1 : α.re = ‖w‖⁻¹ * w.im ∧ α.im = -(‖w‖⁻¹ * w.re) := by
    simp only [hαdef, stripPhase, Complex.real_smul]
    constructor <;> simp <;> rfl
  have hw : 4 * w.im ≤ |w.re| := by
    rcases outerA_cases hp with h | h
    · have hg := (le_max_left _ _).trans_eq (sectionGauge_stripSection hp.1)
      have : 1 ≤ |w.re| := by
        by_contra hlt
        rw [not_le] at hlt
        have h2 := (abs_bend_le_one_iff (slope_pos (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num))).1
          (show |bend (slope (-1)) q.1| ≤ 1 from hlt.le)
        rw [show w.re = q.1 from bend_of_abs_le _ h2] at hlt
        linarith
      linarith [le_abs_self w.im]
    · have : w.im = -1 / 4 := by
        simp only [w, stripSection, move_z_of_stripA _ hp.1, h, SaddleBlock.slope]
        norm_num
      linarith [abs_nonneg w.re]
  have hz : |(-α).arg| ≤ Real.pi - Real.arctan 4 := by
    have hzre : (-α).re = -(‖w‖⁻¹ * w.im) := by rw [Complex.neg_re, h1.1]
    have hzim : (-α).im = ‖w‖⁻¹ * w.re := by rw [Complex.neg_im, h1.2, neg_neg]
    rcases le_or_gt 0 (-α).re with hre | hre
    · have := Complex.abs_arg_le_pi_div_two_iff.2 hre
      linarith [Real.arctan_lt_pi_div_two 4]
    · have hlt : 4 * -(-α).re ≤ |(-α).im| := by
        rw [hzre, hzim, neg_neg, abs_mul, abs_of_pos hκ]
        nlinarith
      have him0 : 0 < |(-α).im| := by linarith
      rcases lt_or_gt_of_ne (abs_pos.1 him0) with him | him
      · rw [abs_of_neg him] at hlt
        have hneg : (-α).arg < -(Real.pi / 2) := by
          by_contra hge
          exact absurd (Complex.abs_arg_le_pi_div_two_iff.1
            (abs_le.2 ⟨not_lt.1 hge, by linarith [Complex.arg_neg_iff.2 him, Real.pi_pos]⟩))
            (not_le.2 hre)
        have hlow := Complex.neg_pi_lt_arg (-α)
        have := Real.arctan_tan (x := (-α).arg + Real.pi) (by linarith) (by linarith)
        rw [Real.tan_add_pi, Complex.tan_arg] at this
        have h4 : Real.arctan 4 ≤ Real.arctan ((-α).im / (-α).re) :=
          Real.arctan_mono (by rw [le_div_iff_of_neg hre]; linarith)
        rw [abs_of_neg (by linarith [Real.pi_pos])]
        linarith
      · rw [abs_of_pos him] at hlt
        have hpos : Real.pi / 2 < (-α).arg := by
          by_contra hge
          exact absurd (Complex.abs_arg_le_pi_div_two_iff.1
            (abs_le.2 ⟨by linarith [Complex.arg_nonneg_iff.2 him.le, Real.pi_pos], not_lt.1 hge⟩))
            (not_le.2 hre)
        have := Real.arctan_tan (x := (-α).arg - Real.pi) (by linarith)
          (by linarith [Complex.arg_le_pi (-α), Real.pi_pos])
        rw [Real.tan_sub_pi, Complex.tan_arg] at this
        have h4 : Real.arctan ((-α).im / (-α).re) ≤ Real.arctan (-4) :=
          Real.arctan_mono (by rw [div_le_iff_of_neg hre]; linarith)
        rw [Real.arctan_neg] at h4
        rw [abs_of_pos (by linarith [Real.pi_pos])]
        linarith
  have hd : 0 < Real.pi - Real.arctan 4 := by
    linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  refine ⟨abs_le.1 ?_, neg_lt_neg (Real.arctan_lt_pi_div_two _), ?_⟩
  · show |-3 * (-α).arg / (Real.pi - Real.arctan 4)| ≤ 3
    rw [abs_div, abs_mul, abs_of_pos hd, div_le_iff₀ hd, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · show -Real.arctan (4 * p.1) < Real.pi / 2
    linarith [Real.neg_pi_div_two_lt_arctan (4 * p.1)]

theorem injOn_bandCoord : InjOn bandCoord (SaddleBlock.swap ⁻¹' outerA) := by
  intro p hp q hq h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hd : Real.pi - Real.arctan 4 ≠ 0 := by
    linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  have hx : p.1 = q.1 :=
    mul_left_cancel₀ (four_ne_zero (α := ℝ)) (Real.arctan_injective (neg_injective h2))
  simp only [bandCoord] at h1
  rw [div_left_inj' hd, mul_right_inj' (by norm_num : (-3 : ℝ) ≠ 0)] at h1
  have hα : stripPhase (SaddleBlock.swap p) = stripPhase (SaddleBlock.swap q) :=
    neg_injective (Complex.ext_norm_arg (by
      rw [norm_neg, norm_neg, norm_stripPhase hp.1, norm_stripPhase hq.1]) h1)
  exact swap_injective (eq_of_stripPhase_eq hp.1 hq.1 hx hα)

end

end StageHandle

end DiscEmbedding
